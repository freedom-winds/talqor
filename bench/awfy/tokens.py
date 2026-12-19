#!/usr/bin/env python3
"""Dual-tokenizer (tiktoken o200k_base & cl100k_base) + stripped LOC analyzer
for the Are We Fast Yet? (AWFY) core benchmark implementations.

Token-counting fairness rules (per docs/v18/AI_BETTER_PLAN.md & CURRENT_STATE.md §3):
1. Shared timing/CLI harness files (harness.{h,py,tq}) and shared SOM Random LCG
   files (som/random.{h,py,tq}) are excluded identically across C++, Python, and Talqor.
2. Any per-file entrypoint footer at/after `=== AWFY HARNESS ===` is truncated
   identically across all three languages before counting.
3. All comments (license headers, block comments, inline comments) and blank
   lines are stripped string-safely.
4. `self.` is strictly preserved in Python and Talqor.
"""
from __future__ import annotations

import argparse
import json
import math
import re
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

import tiktoken

from suite import AWFY_DIR, HARNESS_MARKER, BenchmarkSpec, select_suite, source_path


LANGUAGES = ("python", "talqor", "cpp")

# Static benchmark input payloads excluded from primary core-code token counts
# (and reported separately under raw_* fields) identically across all 3 languages.
_JSON_PAYLOAD_PATTERNS = {
    "python": re.compile(r"(_RAP_BENCHMARK_MINIFIED\s*=\s*)'((?:\\.|[^'\\])*)'"),
    "talqor": re.compile(r'(RAP_BENCHMARK_MINIFIED\s*=\s*)"((?:\\.|[^"\\])*)"'),
    "cpp": re.compile(r'(kRapBenchmarkMinified\s*=\s*)R"([^\s()\\]{0,16})\(([\s\S]*?)\)\2"'),
}


def _unescape_payload(lang: str, literal_body: str) -> str:
    if lang == "cpp":
        return literal_body
    # Decode standard backslash escapes so payload byte counts match the exact UTF-8 input.
    out: List[str] = []
    i = 0
    n = len(literal_body)
    simple = {"n": "\n", "r": "\r", "t": "\t", "b": "\b", "f": "\f", '"': '"', "'": "'", "\\": "\\", "/": "/"}
    while i < n:
        ch = literal_body[i]
        if ch == "\\" and i + 1 < n and literal_body[i + 1] in simple:
            out.append(simple[literal_body[i + 1]])
            i += 2
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def strip_static_payload(lang: str, slug: str, code: str) -> Tuple[str, int]:
    """Strip static data payloads (currently Json's 25,820 B fixture) symmetrically.

    Replaces the literal RHS with `""` identically in Python, Talqor, and C++ so
    the variable declaration and identifier cost stay identical across languages.
    """
    if slug != "json":
        return code, 0
    pattern = _JSON_PAYLOAD_PATTERNS[lang]
    match = pattern.search(code)
    if match is None:
        return code, 0
    raw_body = match.group(3) if lang == "cpp" else match.group(2)
    payload_bytes = len(_unescape_payload(lang, raw_body).encode("utf-8"))
    stripped = code[: match.start()] + match.group(1) + '""' + code[match.end() :]
    return stripped, payload_bytes


def truncate_at_harness(raw: str) -> str:
    kept: List[str] = []
    for line in raw.splitlines():
        if HARNESS_MARKER in line:
            break
        kept.append(line)
    return "\n".join(kept)


def _is_cpp_digit_separator(code: str, quote_pos: int) -> bool:
    """Return True if `'` at `quote_pos` is a C++14/17 numeric digit separator (e.g. 1'000'000, 0xFF'AA)."""
    if quote_pos <= 0 or quote_pos + 1 >= len(code):
        return False
    if not code[quote_pos + 1].isalnum():
        return False
    k = quote_pos - 1
    if not code[k].isalnum():
        return False
    while k > 0 and (code[k - 1].isalnum() or code[k - 1] in ("_", "'", ".")):
        k -= 1
    return code[k].isdigit() or (
        code[k] == "." and k + 1 < quote_pos and code[k + 1].isdigit()
    )


def _match_cpp_raw_string_end(code: str, r_pos: int) -> int:
    """If `code[r_pos:]` starts a C++11/17 raw string `R"delim(...)delim"`, return index past closing `"` else -1."""
    n = len(code)
    if r_pos + 3 >= n or code[r_pos] != "R" or code[r_pos + 1] != '"':
        return -1
    if r_pos > 0:
        prev = code[r_pos - 1]
        if (prev.isalnum() or prev == "_") and prev not in ("u", "U", "L", "8"):
            return -1
    j = r_pos + 2
    while j < n and code[j] != "(":
        if code[j] in ('"', ")", "\\", "\n", "\r", "\t", " ") or (j - (r_pos + 2)) > 16:
            return -1
        j += 1
    if j >= n or code[j] != "(":
        return -1
    delim = code[r_pos + 2 : j]
    closing = f"){delim}\""
    end_idx = code.find(closing, j + 1)
    if end_idx == -1:
        return n
    return end_idx + len(closing)


def strip_c_family_comments(code: str, *, allow_nested_block: bool) -> str:
    """Remove // and /* ... */ comments while preserving string/char/raw literals and C++17 digit separators."""
    out: List[str] = []
    i = 0
    n = len(code)
    in_quote: str = ""
    block_depth = 0

    while i < n:
        ch = code[i]
        nxt = code[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if allow_nested_block and ch == "/" and nxt == "*":
                block_depth += 1
                i += 2
                continue
            if ch == "*" and nxt == "/":
                block_depth -= 1
                i += 2
                continue
            if ch == "\n":
                out.append("\n")
            i += 1
            continue

        if in_quote:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(code[i + 1])
                i += 2
                continue
            if ch == in_quote:
                in_quote = ""
            i += 1
            continue

        if not allow_nested_block and ch == "R" and nxt == '"':
            raw_end = _match_cpp_raw_string_end(code, i)
            if raw_end != -1:
                out.append(code[i:raw_end])
                i = raw_end
                continue

        if not allow_nested_block and ch == "'" and _is_cpp_digit_separator(code, i):
            out.append(ch)
            i += 1
            continue

        if ch in ('"', "'"):
            in_quote = ch
            out.append(ch)
            i += 1
            continue

        if ch == "/" and nxt == "/":
            while i < n and code[i] != "\n":
                i += 1
            continue

        if ch == "/" and nxt == "*":
            block_depth = 1
            i += 2
            continue

        out.append(ch)
        i += 1

    return "".join(out)


def strip_python_comments(code: str) -> str:
    """Remove # comments while preserving single/triple quoted string literals."""
    out: List[str] = []
    i = 0
    n = len(code)
    in_quote: str = ""

    while i < n:
        if in_quote:
            if code[i] == "\\" and i + 1 < n:
                out.append(code[i])
                out.append(code[i + 1])
                i += 2
                continue
            if code.startswith(in_quote, i):
                out.append(in_quote)
                i += len(in_quote)
                in_quote = ""
                continue
            out.append(code[i])
            i += 1
            continue

        if code.startswith('"""', i) or code.startswith("'''", i):
            q = code[i : i + 3]
            in_quote = q
            out.append(q)
            i += 3
            continue

        if code[i] in ('"', "'"):
            in_quote = code[i]
            out.append(code[i])
            i += 1
            continue

        if code[i] == "#":
            while i < n and code[i] != "\n":
                i += 1
            continue

        out.append(code[i])
        i += 1

    return "".join(out)


def extract_core_source(lang: str, raw: str, *, slug: str = "", exclude_static_payload: bool = False) -> Tuple[str, int]:
    body = truncate_at_harness(raw)
    if lang == "python":
        uncommented = strip_python_comments(body)
    elif lang == "cpp":
        uncommented = strip_c_family_comments(body, allow_nested_block=False)
    elif lang == "talqor":
        uncommented = strip_c_family_comments(body, allow_nested_block=True)
    else:
        raise ValueError(f"Unsupported language: {lang}")

    payload_bytes = 0
    if exclude_static_payload and slug:
        uncommented, payload_bytes = strip_static_payload(lang, slug, uncommented)

    non_empty_lines = [line.rstrip() for line in uncommented.splitlines() if line.strip()]
    return "\n".join(non_empty_lines), payload_bytes


def geomean(values: Sequence[float]) -> float:
    vals = [v for v in values if v > 0.0]
    if not vals:
        return float("nan")
    return math.exp(sum(math.log(v) for v in vals) / len(vals))


def compute_token_report(specs: Sequence[BenchmarkSpec]) -> Dict[str, object]:
    enc_o200k = tiktoken.get_encoding("o200k_base")
    enc_cl100k = tiktoken.get_encoding("cl100k_base")

    rows: List[Dict[str, object]] = []
    totals = {
        lang: {"o200k_base": 0, "cl100k_base": 0, "loc": 0}
        for lang in LANGUAGES
    }
    raw_totals = {
        lang: {"raw_o200k_base": 0, "raw_cl100k_base": 0}
        for lang in LANGUAGES
    }
    total_payload_bytes = 0

    for spec in specs:
        per_lang: Dict[str, Dict[str, object]] = {}
        row_payload_bytes = 0
        for lang in LANGUAGES:
            path = source_path(lang, spec.slug)
            raw = path.read_text(encoding="utf-8")
            raw_core, _ = extract_core_source(lang, raw, slug=spec.slug, exclude_static_payload=False)
            core, payload_bytes = extract_core_source(lang, raw, slug=spec.slug, exclude_static_payload=True)
            o200k_cnt = len(enc_o200k.encode(core))
            cl100k_cnt = len(enc_cl100k.encode(core))
            raw_o200k_cnt = len(enc_o200k.encode(raw_core))
            raw_cl100k_cnt = len(enc_cl100k.encode(raw_core))
            loc = len(core.splitlines()) if core else 0
            entry: Dict[str, object] = {
                "file": str(path.relative_to(AWFY_DIR)).replace("\\", "/"),
                "o200k_base": o200k_cnt,
                "cl100k_base": cl100k_cnt,
                "loc": loc,
                "o200k_per_loc": round(o200k_cnt / loc, 3) if loc else 0.0,
            }
            if payload_bytes > 0:
                entry["raw_o200k_base"] = raw_o200k_cnt
                entry["raw_cl100k_base"] = raw_cl100k_cnt
                entry["json_payload_bytes"] = payload_bytes
                row_payload_bytes = max(row_payload_bytes, payload_bytes)
            per_lang[lang] = entry
            totals[lang]["o200k_base"] += o200k_cnt
            totals[lang]["cl100k_base"] += cl100k_cnt
            totals[lang]["loc"] += loc
            raw_totals[lang]["raw_o200k_base"] += raw_o200k_cnt
            raw_totals[lang]["raw_cl100k_base"] += raw_cl100k_cnt

        cpp_o200k = max(1, int(per_lang["cpp"]["o200k_base"]))
        cpp_cl100k = max(1, int(per_lang["cpp"]["cl100k_base"]))
        py_o200k = max(1, int(per_lang["python"]["o200k_base"]))

        row: Dict[str, object] = {
            "benchmark": spec.name,
            "slug": spec.slug,
            "tier": spec.tier,
            "languages": per_lang,
            "ratios_o200k": {
                "python_vs_cpp": per_lang["python"]["o200k_base"] / cpp_o200k,
                "talqor_vs_cpp": per_lang["talqor"]["o200k_base"] / cpp_o200k,
                "talqor_vs_python": per_lang["talqor"]["o200k_base"] / py_o200k,
            },
            "ratios_cl100k": {
                "python_vs_cpp": per_lang["python"]["cl100k_base"] / cpp_cl100k,
                "talqor_vs_cpp": per_lang["talqor"]["cl100k_base"] / cpp_cl100k,
            },
        }
        if row_payload_bytes > 0:
            total_payload_bytes += row_payload_bytes
            raw_cpp_o200k = max(1, int(per_lang["cpp"]["raw_o200k_base"]))
            raw_cpp_cl100k = max(1, int(per_lang["cpp"]["raw_cl100k_base"]))
            raw_py_o200k = max(1, int(per_lang["python"]["raw_o200k_base"]))
            row["json_payload_bytes"] = row_payload_bytes
            row["raw_ratios_o200k"] = {
                "python_vs_cpp": per_lang["python"]["raw_o200k_base"] / raw_cpp_o200k,
                "talqor_vs_cpp": per_lang["talqor"]["raw_o200k_base"] / raw_cpp_o200k,
                "talqor_vs_python": per_lang["talqor"]["raw_o200k_base"] / raw_py_o200k,
            }
            row["raw_ratios_cl100k"] = {
                "python_vs_cpp": per_lang["python"]["raw_cl100k_base"] / raw_cpp_cl100k,
                "talqor_vs_cpp": per_lang["talqor"]["raw_cl100k_base"] / raw_cpp_cl100k,
            }
        rows.append(row)

    cpp_tot_o200k = max(1, totals["cpp"]["o200k_base"])
    cpp_tot_cl100k = max(1, totals["cpp"]["cl100k_base"])
    py_tot_o200k = max(1, totals["python"]["o200k_base"])

    summary = {
        "benchmark_count": len(rows),
        "totals": {
            lang: {
                **totals[lang],
                "o200k_per_loc": round(
                    totals[lang]["o200k_base"] / max(1, totals[lang]["loc"]), 2
                ),
            }
            for lang in LANGUAGES
        },
        "total_ratios_o200k": {
            "python_vs_cpp": totals["python"]["o200k_base"] / cpp_tot_o200k,
            "talqor_vs_cpp": totals["talqor"]["o200k_base"] / cpp_tot_o200k,
            "talqor_vs_python": totals["talqor"]["o200k_base"] / py_tot_o200k,
            "cpp_vs_cpp": 1.0,
        },
        "total_ratios_cl100k": {
            "python_vs_cpp": totals["python"]["cl100k_base"] / cpp_tot_cl100k,
            "talqor_vs_cpp": totals["talqor"]["cl100k_base"] / cpp_tot_cl100k,
            "cpp_vs_cpp": 1.0,
        },
        "geomean_ratios_o200k": {
            "python_vs_cpp": geomean([r["ratios_o200k"]["python_vs_cpp"] for r in rows]),
            "talqor_vs_cpp": geomean([r["ratios_o200k"]["talqor_vs_cpp"] for r in rows]),
            "talqor_vs_python": geomean([r["ratios_o200k"]["talqor_vs_python"] for r in rows]),
            "cpp_vs_cpp": 1.0,
        },
        "geomean_ratios_cl100k": {
            "python_vs_cpp": geomean([r["ratios_cl100k"]["python_vs_cpp"] for r in rows]),
            "talqor_vs_cpp": geomean([r["ratios_cl100k"]["talqor_vs_cpp"] for r in rows]),
            "cpp_vs_cpp": 1.0,
        },
    }
    if total_payload_bytes > 0:
        raw_cpp_tot_o200k = max(1, raw_totals["cpp"]["raw_o200k_base"])
        raw_cpp_tot_cl100k = max(1, raw_totals["cpp"]["raw_cl100k_base"])
        raw_py_tot_o200k = max(1, raw_totals["python"]["raw_o200k_base"])
        summary["json_payload_bytes"] = total_payload_bytes
        summary["raw_totals"] = raw_totals
        summary["raw_total_ratios_o200k"] = {
            "python_vs_cpp": raw_totals["python"]["raw_o200k_base"] / raw_cpp_tot_o200k,
            "talqor_vs_cpp": raw_totals["talqor"]["raw_o200k_base"] / raw_cpp_tot_o200k,
            "talqor_vs_python": raw_totals["talqor"]["raw_o200k_base"] / raw_py_tot_o200k,
            "cpp_vs_cpp": 1.0,
        }
        summary["raw_total_ratios_cl100k"] = {
            "python_vs_cpp": raw_totals["python"]["raw_cl100k_base"] / raw_cpp_tot_cl100k,
            "talqor_vs_cpp": raw_totals["talqor"]["raw_cl100k_base"] / raw_cpp_tot_cl100k,
            "cpp_vs_cpp": 1.0,
        }

    return {
        "tokenizers": ["o200k_base", "cl100k_base"],
        "rules": {
            "excluded_files": [
                "cpp/harness.h",
                "cpp/som/random.h",
                "python/harness.py",
                "python/som/random.py",
                "talqor/harness.tq",
                "talqor/som/random.tq",
            ],
            "harness_marker": HARNESS_MARKER,
            "strip_comments": True,
            "strip_blank_lines": True,
            "preserve_self": True,
            "exclude_static_payload": True,
        },
        "benchmarks": rows,
        "summary": summary,
    }


def render_markdown_table(report: Dict[str, object]) -> str:
    rows = report["benchmarks"]
    summary = report["summary"]
    totals = summary["totals"]
    gm = summary["geomean_ratios_o200k"]
    tr = summary["total_ratios_o200k"]

    lines = [
        "## AWFY Core Code Token & LOC Analysis",
        "",
        "| Benchmark | Python `o200k` (`cl100k` / LOC) | Talqor `o200k` (`cl100k` / LOC) | C++ `o200k` (`cl100k` / LOC) | Py / C++ | Talqor / C++ |",
        "|---|---:|---:|---:|---:|---:|",
    ]
    for r in rows:
        py = r["languages"]["python"]
        tq = r["languages"]["talqor"]
        cpp = r["languages"]["cpp"]
        rat = r["ratios_o200k"]
        lines.append(
            f"| {r['benchmark']} | "
            f"{py['o200k_base']:,} ({py['cl100k_base']:,} / {py['loc']}) | "
            f"{tq['o200k_base']:,} ({tq['cl100k_base']:,} / {tq['loc']}) | "
            f"{cpp['o200k_base']:,} ({cpp['cl100k_base']:,} / {cpp['loc']}) | "
            f"{rat['python_vs_cpp']:.2f}x | "
            f"{rat['talqor_vs_cpp']:.2f}x |"
        )

    py_t = totals["python"]
    tq_t = totals["talqor"]
    cpp_t = totals["cpp"]
    lines.append(
        f"| **Total ({summary['benchmark_count']} benchmarks)** | "
        f"**{py_t['o200k_base']:,}** ({py_t['cl100k_base']:,} / {py_t['loc']}) | "
        f"**{tq_t['o200k_base']:,}** ({tq_t['cl100k_base']:,} / {tq_t['loc']}) | "
        f"**{cpp_t['o200k_base']:,}** ({cpp_t['cl100k_base']:,} / {cpp_t['loc']}) | "
        f"**{tr['python_vs_cpp']:.2f}x** (geomean **{gm['python_vs_cpp']:.2f}x**) | "
        f"**{tr['talqor_vs_cpp']:.2f}x** (geomean **{gm['talqor_vs_cpp']:.2f}x**) |"
    )
    lines.append("")
    lines.append(
        f"- Tokens/LOC (`o200k_base`): Python `{py_t['o200k_per_loc']:.2f}`, "
        f"Talqor `{tq_t['o200k_per_loc']:.2f}`, C++ `{cpp_t['o200k_per_loc']:.2f}`."
    )
    if "json_payload_bytes" in summary:
        payload_b = summary["json_payload_bytes"]
        tr_cl = summary["total_ratios_cl100k"]
        raw_t = summary["raw_totals"]
        raw_o = summary["raw_total_ratios_o200k"]
        raw_c = summary["raw_total_ratios_cl100k"]
        lines.append(
            f"- Core metrics above exclude the `{payload_b:,}` B static `Json` payload string "
            f"(replaced symmetrically with `\"\"`); `Talqor / C++` total = `{tr['talqor_vs_cpp']:.3f}x` "
            f"(`o200k_base`), `{tr_cl['talqor_vs_cpp']:.3f}x` (`cl100k_base`)."
        )
        json_row = next((r for r in rows if r.get("json_payload_bytes", 0) > 0), None)
        if json_row is not None:
            j_py = json_row["languages"]["python"]
            j_tq = json_row["languages"]["talqor"]
            j_cpp = json_row["languages"]["cpp"]
            j_rat = json_row["raw_ratios_o200k"]
            lines.append(
                f"- Raw `Json` (incl. `{payload_b:,}` B payload): "
                f"Python `{j_py['raw_o200k_base']:,}` (`{j_py['raw_cl100k_base']:,}`), "
                f"Talqor `{j_tq['raw_o200k_base']:,}` (`{j_tq['raw_cl100k_base']:,}`), "
                f"C++ `{j_cpp['raw_o200k_base']:,}` (`{j_cpp['raw_cl100k_base']:,}`); "
                f"Py/C++ `{j_rat['python_vs_cpp']:.3f}x`, Talqor/C++ `{j_rat['talqor_vs_cpp']:.3f}x`."
            )
        lines.append(
            f"- Raw Total (incl. `{payload_b:,}` B payload): "
            f"Python `{raw_t['python']['raw_o200k_base']:,}` (`{raw_t['python']['raw_cl100k_base']:,}`), "
            f"Talqor `{raw_t['talqor']['raw_o200k_base']:,}` (`{raw_t['talqor']['raw_cl100k_base']:,}`), "
            f"C++ `{raw_t['cpp']['raw_o200k_base']:,}` (`{raw_t['cpp']['raw_cl100k_base']:,}`); "
            f"Talqor/C++ `{raw_o['talqor_vs_cpp']:.3f}x` (`o200k_base`), `{raw_c['talqor_vs_cpp']:.3f}x` (`cl100k_base`)."
        )
    return "\n".join(lines) + "\n"


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Analyze core LLM tokens (o200k_base & cl100k_base) and stripped LOC across AWFY Python, Talqor, and C++."
    )
    parser.add_argument(
        "--suite",
        default="micro",
        choices=("micro", "macro", "all", "all14"),
        help="Benchmark subset to analyze (default: micro).",
    )
    parser.add_argument(
        "--benchmarks",
        default="",
        help="Optional comma-separated benchmark names/slugs.",
    )
    parser.add_argument(
        "--json-out",
        default="",
        help="Optional path to write full JSON token report.",
    )
    parser.add_argument(
        "--md-out",
        default="",
        help="Optional path to write Markdown token table.",
    )
    return parser.parse_args()


def main() -> int:
    args = parse_args()
    specs = select_suite(args.suite, args.benchmarks)
    report = compute_token_report(specs)
    md = render_markdown_table(report)
    print(md, end="")

    if args.json_out:
        out_path = Path(args.json_out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        with out_path.open("w", encoding="utf-8", newline="\n") as fh:
            json.dump(report, fh, indent=2)
            fh.write("\n")

    if args.md_out:
        md_path = Path(args.md_out)
        md_path.parent.mkdir(parents=True, exist_ok=True)
        with md_path.open("w", encoding="utf-8", newline="\n") as fh:
            fh.write(md)

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
