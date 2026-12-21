#!/usr/bin/env python3
"""Full-corpus Lean 4 axiom, theorem-count, and C12/C14 hygiene auditor for SSCC.

Dynamically discovers every `SSCC.<Mod>` module imported in `formal/sscc/SSCC.lean`,
extracts every `theorem` and `lemma` declaration with namespace-aware resolution,
and verifies in batch via `lake env lean --stdin`:
  1. Direct `#print axioms` on 100% of all parsed public theorems/lemmas;
  2. Compiled `Lean.Environment` (`Lean.collectAxioms`) audit across 100% of all
     `SSCC.*` module constants (including `private` theorems/lemmas and checking
     0 `ConstantInfo.axiomInfo` declarations);
  3. Exact C12/C14 raw-text forbidden-token regex and UTF-8 no-BOM + LF hygiene;
  4. Writes machine-readable audit JSON to `artifact/results/lean_axioms_audit_latest.json`.

Uses Python 3.10+ standard library only.
"""

from __future__ import annotations

import argparse
import datetime as _dt
import json
import pathlib
import re
import subprocess
import sys
from typing import Dict, List, Optional, Sequence, Tuple

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
FORBIDDEN_TOKEN_RE = re.compile(
    r"\b(sorry|admit|axiom|unsafe|implemented_by|extern|partial)\b",
    re.IGNORECASE,
)
IMPORT_MOD_RE = re.compile(r"^\s*import\s+SSCC\.([A-Za-z0-9_]+)\b", re.MULTILINE)

# Matches Lean 4 declarations at line start (after optional attributes / modifiers).
DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?P<mods>(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*)"
    r"(?P<kind>theorem|lemma)\s+"
    r"(?P<name>[A-Za-z_][A-Za-z0-9_'.]*)"
)
NAMESPACE_RE = re.compile(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_'.]*)\s*$")
SECTION_RE = re.compile(r"^\s*section(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?\s*$")
END_RE = re.compile(r"^\s*end(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?\s*$")

PRINT_AXIOMS_DEPS_RE = re.compile(r"^'(.+)' depends on axioms: \[([^\]]*)\]\s*$")
PRINT_AXIOMS_NONE_RE = re.compile(r"^'(.+)' does not depend on any axioms\s*$")


def count_lines_exact(text: str) -> int:
    """Match `artifact/verify_claims.py` exact line-counting convention."""
    return text.count("\n") + (0 if text.endswith("\n") or not text else 1)


def strip_lean_comments_and_strings(text: str) -> str:
    """Strip nested `/- ... -/` block comments, `-- ...` line comments, and string literals
    while preserving exact newline positions so line numbers never shift."""
    out: List[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_string = False

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                if nxt == "\n":
                    out.append(" \n")
                else:
                    out.append("  ")
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
        elif ch == "-" and nxt == "-":
            # Line comment runs until newline
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
        elif ch == '"':
            in_string = True
            out.append(" ")
            i += 1
        else:
            out.append(ch)
            i += 1

    return "".join(out)


def parse_module_theorems(text: str) -> Tuple[List[Dict[str, object]], List[Dict[str, object]]]:
    """Parse all `theorem` and `lemma` declarations with exact Lean namespace resolution.

    Returns `(public_decls, private_decls)` where each entry carries:
      `{"full_name", "short_name", "kind", "line", "is_private", "is_protected"}`.
    """
    cleaned = strip_lean_comments_and_strings(text)
    # Scope stack entries: (kind: "namespace" | "section", parts: List[str])
    scopes: List[Tuple[str, List[str]]] = []
    public_decls: List[Dict[str, object]] = []
    private_decls: List[Dict[str, object]] = []

    def current_ns() -> List[str]:
        parts: List[str] = []
        for skind, sparts in scopes:
            if skind == "namespace":
                parts.extend(sparts)
        return parts

    for lineno, line in enumerate(cleaned.splitlines(), start=1):
        m_ns = NAMESPACE_RE.match(line)
        if m_ns:
            scopes.append(("namespace", m_ns.group(1).split(".")))
            continue

        m_sec = SECTION_RE.match(line)
        if m_sec:
            sname = m_sec.group(1)
            scopes.append(("section", sname.split(".") if sname else []))
            continue

        m_end = END_RE.match(line)
        if m_end:
            ename = m_end.group(1)
            if not scopes:
                continue
            if ename is None:
                scopes.pop()
            else:
                target_parts = ename.split(".")
                # Pop matching tail of scopes (supports `end A.B` closing `namespace A.B`
                # or nested `namespace A` + `namespace B`).
                rem = list(target_parts)
                while rem and scopes:
                    _, top_parts = scopes[-1]
                    if top_parts == rem[-len(top_parts):] and top_parts:
                        scopes.pop()
                        rem = rem[: len(rem) - len(top_parts)]
                    else:
                        scopes.pop()
                        break
            continue

        m_decl = DECL_RE.match(line)
        if m_decl:
            mods = set(m_decl.group("mods").split())
            kind = m_decl.group("kind")
            short_name = m_decl.group("name")
            ns_parts = current_ns()
            full_name = ".".join(ns_parts + [short_name]) if ns_parts else short_name
            entry: Dict[str, object] = {
                "full_name": full_name,
                "short_name": short_name,
                "kind": kind,
                "line": lineno,
                "is_private": "private" in mods,
                "is_protected": "protected" in mods,
            }
            if "private" in mods:
                private_decls.append(entry)
            else:
                public_decls.append(entry)

    return public_decls, private_decls


def run_print_axioms_batch(
    sscc_root: pathlib.Path,
    modules: Sequence[str],
    public_names: Sequence[str],
) -> Tuple[int, Dict[str, List[str]], List[str]]:
    """Invoke `lake env lean --stdin` once to run `#print axioms` on every public theorem/lemma."""
    script_lines = [f"import SSCC.{m}" for m in modules]
    script_lines.append("")
    for name in public_names:
        script_lines.append(f"#print axioms {name}")
    script = "\n".join(script_lines) + "\n"

    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=script.encode("utf-8"),
        cwd=str(sscc_root),
        capture_output=True,
        check=False,
    )
    stdout = proc.stdout.decode("utf-8", errors="replace")
    stderr = proc.stderr.decode("utf-8", errors="replace")

    axioms_map: Dict[str, List[str]] = {}
    diagnostics: List[str] = []

    logical_lines: List[str] = []
    pending: Optional[str] = None
    for raw_line in stdout.splitlines():
        s = raw_line.strip()
        if not s:
            continue
        if pending is not None:
            pending = f"{pending} {s}"
            if "]" in s:
                logical_lines.append(pending)
                pending = None
        elif "depends on axioms: [" in s and "]" not in s:
            pending = s
        else:
            logical_lines.append(s)
    if pending is not None:
        logical_lines.append(pending)

    for s in logical_lines:
        m_none = PRINT_AXIOMS_NONE_RE.match(s)
        if m_none:
            axioms_map[m_none.group(1)] = []
            continue
        m_deps = PRINT_AXIOMS_DEPS_RE.match(s)
        if m_deps:
            raw_list = m_deps.group(2).strip()
            axioms = [a.strip() for a in raw_list.split(",") if a.strip()] if raw_list else []
            axioms_map[m_deps.group(1)] = axioms
            continue
        diagnostics.append(f"stdout: {s}")

    for line in stderr.splitlines():
        s = line.strip()
        if s:
            diagnostics.append(f"stderr: {s}")

    return proc.returncode, axioms_map, diagnostics


def run_env_full_audit(
    sscc_root: pathlib.Path,
    modules: Sequence[str],
) -> Tuple[int, Dict[str, object], List[str]]:
    """Inspect compiled `Lean.Environment` across every `SSCC.*` module using `Lean.collectAxioms`
    on 100% of `thmInfo` constants (including `private` theorems/lemmas) and verifying zero
    `axiomInfo` declarations inside `SSCC.*`."""
    imports = "\n".join(f"import SSCC.{m}" for m in modules)
    lean_code = f"""{imports}
import Lean

open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut modCount : Nat := 0
  let mut thmCount : Nat := 0
  let mut defCount : Nat := 0
  let mut customAxioms : List String := []
  let mut badAxiomDecls : List String := []
  for i in [:env.header.moduleNames.size] do
    let mname := env.header.moduleNames[i]!
    if mname.getRoot == `SSCC then
      modCount := modCount + 1
      let mdata := env.header.moduleData[i]!
      for c in mdata.constants do
        match c with
        | .axiomInfo info =>
          customAxioms := customAxioms.concat s!"{{mname}}:{{info.name}}"
        | .thmInfo info =>
          thmCount := thmCount + 1
          let axs ← Lean.collectAxioms info.name
          let bad := axs.toList.filter (fun ax => !allowed.contains ax)
          if !bad.isEmpty then
            badAxiomDecls := badAxiomDecls.concat s!"{{info.name}}={{bad}}"
        | .defnInfo info =>
          defCount := defCount + 1
          let axs ← Lean.collectAxioms info.name
          let bad := axs.toList.filter (fun ax => !allowed.contains ax)
          if !bad.isEmpty then
            badAxiomDecls := badAxiomDecls.concat s!"{{info.name}}={{bad}}"
        | _ => pure ()
  IO.println s!"ENV_AUDIT_MODS={{modCount}}"
  IO.println s!"ENV_AUDIT_THMS={{thmCount}}"
  IO.println s!"ENV_AUDIT_DEFS={{defCount}}"
  IO.println s!"ENV_AUDIT_CUSTOM_AXIOMS={{customAxioms.length}}"
  for a in customAxioms do
    IO.println s!"ENV_CUSTOM_AXIOM: {{a}}"
  IO.println s!"ENV_AUDIT_BAD_DECLS={{badAxiomDecls.length}}"
  for b in badAxiomDecls do
    IO.println s!"ENV_BAD_DECL: {{b}}"
"""
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=lean_code.encode("utf-8"),
        cwd=str(sscc_root),
        capture_output=True,
        check=False,
    )
    stdout = proc.stdout.decode("utf-8", errors="replace")
    stderr = proc.stderr.decode("utf-8", errors="replace")

    info: Dict[str, object] = {
        "modules_in_env": 0,
        "thm_constants_checked": 0,
        "def_constants_checked": 0,
        "custom_axioms_declared": 0,
        "bad_axiom_decls": 0,
        "custom_axiom_list": [],
        "bad_decl_list": [],
    }
    diagnostics: List[str] = []

    for line in stdout.splitlines():
        s = line.strip()
        if not s:
            continue
        if s.startswith("ENV_AUDIT_MODS="):
            info["modules_in_env"] = int(s.split("=", 1)[1])
        elif s.startswith("ENV_AUDIT_THMS="):
            info["thm_constants_checked"] = int(s.split("=", 1)[1])
        elif s.startswith("ENV_AUDIT_DEFS="):
            info["def_constants_checked"] = int(s.split("=", 1)[1])
        elif s.startswith("ENV_AUDIT_CUSTOM_AXIOMS="):
            info["custom_axioms_declared"] = int(s.split("=", 1)[1])
        elif s.startswith("ENV_AUDIT_BAD_DECLS="):
            info["bad_axiom_decls"] = int(s.split("=", 1)[1])
        elif s.startswith("ENV_CUSTOM_AXIOM: "):
            info["custom_axiom_list"].append(s[len("ENV_CUSTOM_AXIOM: "):])
        elif s.startswith("ENV_BAD_DECL: "):
            info["bad_decl_list"].append(s[len("ENV_BAD_DECL: "):])
        else:
            diagnostics.append(f"env-stdout: {s}")

    for line in stderr.splitlines():
        s = line.strip()
        if s:
            diagnostics.append(f"env-stderr: {s}")

    return proc.returncode, info, diagnostics


def run_self_test() -> int:
    """Self-test the comment/string stripper and namespace-aware theorem parser."""
    sample = """
/- Outer comment
   /- Nested block comment with theorem fake1 : True := trivial -/
   namespace FakeNs
   theorem fake2 : True := trivial
-/
-- line comment: theorem fake3 : True := trivial
namespace SSCC
section OuterSec
theorem t_top : True := trivial
private lemma p_top : True := trivial
namespace Inner.Sub
def msg : String := "theorem fake4 : True := trivial"
protected theorem t_inner : True := trivial
theorem Foo.bar : True := trivial
end Inner.Sub
section AnonSec
lemma l_after_sub : True := trivial
end
end OuterSec
end SSCC
"""
    pub, priv = parse_module_theorems(sample)
    pub_names = [str(d["full_name"]) for d in pub]
    priv_names = [str(d["full_name"]) for d in priv]
    expected_pub = [
        "SSCC.t_top",
        "SSCC.Inner.Sub.t_inner",
        "SSCC.Inner.Sub.Foo.bar",
        "SSCC.l_after_sub",
    ]
    expected_priv = ["SSCC.p_top"]
    assert pub_names == expected_pub, f"Expected {expected_pub}, got {pub_names}"
    assert priv_names == expected_priv, f"Expected {expected_priv}, got {priv_names}"
    m_primed = PRINT_AXIOMS_DEPS_RE.match("'SSCC.CoreIR.renameVal_symm_cancel'' depends on axioms: [propext]")
    assert m_primed and m_primed.group(1) == "SSCC.CoreIR.renameVal_symm_cancel'"
    m_primed_none = PRINT_AXIOMS_NONE_RE.match("'SSCC.foo'' does not depend on any axioms")
    assert m_primed_none and m_primed_none.group(1) == "SSCC.foo'"
    print(f"SELF_TEST_OK (pub={pub_names}, priv={priv_names})")
    return 0


def audit_sscc(
    sscc_root: pathlib.Path,
    out_path: Optional[pathlib.Path],
    run_env: bool = True,
) -> Tuple[int, Dict[str, object]]:
    repo_root = sscc_root.parent.parent
    root_lean = sscc_root / "SSCC.lean"
    if not root_lean.is_file():
        raise FileNotFoundError(f"Missing {root_lean}")

    toolchain_file = sscc_root / "lean-toolchain"
    lean_toolchain = (
        toolchain_file.read_text(encoding="utf-8").strip()
        if toolchain_file.is_file()
        else "unknown"
    )

    root_raw = root_lean.read_bytes()
    root_bom = root_raw.startswith(b"\xef\xbb\xbf")
    root_cr = b"\r" in root_raw
    root_text = root_raw.decode("utf-8")
    root_loc = count_lines_exact(root_text)
    root_forbidden = sorted(set(FORBIDDEN_TOKEN_RE.findall(root_text)))
    modules = list(dict.fromkeys(IMPORT_MOD_RE.findall(root_text)))
    if not modules:
        raise RuntimeError(f"No `import SSCC.<Mod>` found in {root_lean}")

    module_reports: List[Dict[str, object]] = []
    all_public_decls: List[Tuple[str, Dict[str, object]]] = []
    all_private_count = 0
    total_loc = root_loc
    encoding_issues: List[str] = []
    forbidden_issues: List[str] = []

    if root_bom or root_cr:
        encoding_issues.append("SSCC.lean")
    if root_forbidden:
        forbidden_issues.append(f"SSCC.lean: {root_forbidden}")

    for mod in modules:
        mp = sscc_root / "SSCC" / f"{mod}.lean"
        if not mp.is_file():
            raise FileNotFoundError(f"Imported module missing: {mp}")
        raw = mp.read_bytes()
        has_bom = raw.startswith(b"\xef\xbb\xbf")
        has_cr = b"\r" in raw
        text = raw.decode("utf-8")
        loc = count_lines_exact(text)
        total_loc += loc
        forbid_hits = sorted(set(FORBIDDEN_TOKEN_RE.findall(text)))

        if has_bom or has_cr:
            encoding_issues.append(f"SSCC/{mod}.lean")
        if forbid_hits:
            forbidden_issues.append(f"SSCC/{mod}.lean: {forbid_hits}")

        pub_decls, priv_decls = parse_module_theorems(text)
        all_private_count += len(priv_decls)
        for d in pub_decls:
            all_public_decls.append((f"SSCC.{mod}", d))

        try:
            rel_path = mp.relative_to(repo_root).as_posix()
        except ValueError:
            rel_path = mp.as_posix()

        module_reports.append(
            {
                "module": f"SSCC.{mod}",
                "path": rel_path,
                "loc": loc,
                "utf8_no_bom": not has_bom,
                "lf_only": not has_cr,
                "forbidden_token_hits": forbid_hits,
                "public_theorems_lemmas": len(pub_decls),
                "private_theorems_lemmas": len(priv_decls),
                "total_theorems_lemmas": len(pub_decls) + len(priv_decls),
                "_public_names": [str(d["full_name"]) for d in pub_decls],
            }
        )

    public_names = [str(d["full_name"]) for _, d in all_public_decls]
    # Guard against duplicate public names across modules
    seen_pub: set[str] = set()
    dup_pub: List[str] = []
    for nm in public_names:
        if nm in seen_pub:
            dup_pub.append(nm)
        seen_pub.add(nm)

    rc_print, axioms_map, diag_print = run_print_axioms_batch(sscc_root, modules, public_names)

    missing_names = [nm for nm in public_names if nm not in axioms_map]
    disallowed_map: Dict[str, List[str]] = {}
    histogram: Dict[str, int] = {"none": 0, "propext": 0, "Classical.choice": 0, "Quot.sound": 0}

    for nm in public_names:
        if nm not in axioms_map:
            continue
        axs = axioms_map[nm]
        if not axs:
            histogram["none"] += 1
        bad = [a for a in axs if a not in ALLOWED_AXIOMS]
        if bad:
            disallowed_map[nm] = bad
        for a in axs:
            histogram[a] = histogram.get(a, 0) + 1

    for mrep in module_reports:
        mnames: List[str] = mrep.pop("_public_names")
        verified_cnt = sum(1 for nm in mnames if nm in axioms_map and nm not in disallowed_map)
        used_set = sorted({a for nm in mnames for a in axioms_map.get(nm, [])})
        mrep["print_axioms_verified"] = verified_cnt
        mrep["all_axioms_used"] = used_set

    rc_env = 0
    env_info: Dict[str, object] = {
        "enabled": run_env,
        "modules_in_env": 0,
        "thm_constants_checked": 0,
        "def_constants_checked": 0,
        "custom_axioms_declared": 0,
        "bad_axiom_decls": 0,
        "custom_axiom_list": [],
        "bad_decl_list": [],
    }
    diag_env: List[str] = []
    if run_env:
        rc_env, env_res, diag_env = run_env_full_audit(sscc_root, modules)
        env_info.update(env_res)

    all_diags = diag_print + diag_env
    passed = (
        rc_print == 0
        and rc_env == 0
        and len(all_diags) == 0
        and len(dup_pub) == 0
        and len(missing_names) == 0
        and len(disallowed_map) == 0
        and len(encoding_issues) == 0
        and len(forbidden_issues) == 0
        and int(env_info["custom_axioms_declared"]) == 0
        and int(env_info["bad_axiom_decls"]) == 0
        and (not run_env or int(env_info["modules_in_env"]) >= len(modules))
    )

    report: Dict[str, object] = {
        "schema_version": 1,
        "generated_utc": _dt.datetime.now(_dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "lean_toolchain": lean_toolchain,
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "status": "PASS" if passed else "FAIL",
        "root_file": {
            "path": "formal/sscc/SSCC.lean",
            "loc": root_loc,
            "utf8_no_bom": not root_bom,
            "lf_only": not root_cr,
            "forbidden_token_hits": root_forbidden,
            "imported_modules": [f"SSCC.{m}" for m in modules],
        },
        "totals": {
            "modules": len(modules),
            "files_checked": len(modules) + 1,
            "total_loc": total_loc,
            "public_theorems_lemmas": len(public_names),
            "private_theorems_lemmas": all_private_count,
            "total_theorems_lemmas": len(public_names) + all_private_count,
            "print_axioms_checked": len(axioms_map),
            "print_axioms_missing": len(missing_names),
            "print_axioms_disallowed": len(disallowed_map),
            "env_thm_constants_checked": int(env_info["thm_constants_checked"]),
            "env_def_constants_checked": int(env_info["def_constants_checked"]),
            "env_custom_axioms_declared": int(env_info["custom_axioms_declared"]),
            "env_disallowed_axioms": int(env_info["bad_axiom_decls"]),
            "forbidden_token_hits": len(forbidden_issues),
            "encoding_issues": len(encoding_issues),
            "lean_warnings_or_errors": len(all_diags),
        },
        "axiom_usage_histogram": histogram,
        "env_audit": env_info,
        "modules": module_reports,
        "public_theorem_axioms": {
            nm: sorted(set(axioms_map[nm]))
            for nm in public_names
            if nm in axioms_map
        },
        "failures": {
            "rc_print": rc_print,
            "rc_env": rc_env,
            "duplicate_public_names": dup_pub,
            "missing_print_axioms": missing_names[:25],
            "disallowed_print_axioms": disallowed_map,
            "encoding_issues": encoding_issues,
            "forbidden_token_issues": forbidden_issues,
            "lean_diagnostics": all_diags[:25],
        },
    }

    if out_path is not None:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_text = json.dumps(report, indent=2, ensure_ascii=False) + "\n"
        out_path.write_bytes(out_text.encode("utf-8"))

    return (0 if passed else 1), report


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Full Lean 4 axiom, theorem-count, and C12/C14 hygiene verifier for SSCC."
    )
    default_sscc = pathlib.Path(__file__).resolve().parent
    default_out = default_sscc.parent.parent / "artifact" / "results" / "lean_axioms_audit_latest.json"
    parser.add_argument("--sscc-root", type=pathlib.Path, default=default_sscc)
    parser.add_argument("--out", type=pathlib.Path, default=default_out)
    parser.add_argument("--no-write", action="store_true", help="Do not write JSON output file.")
    parser.add_argument(
        "--no-env-audit",
        action="store_true",
        help="Skip compiled Lean.Environment private/constant audit (run #print axioms only).",
    )
    parser.add_argument("--self-test", action="store_true", help="Run built-in parser self-test.")
    args = parser.parse_args(argv)

    if args.self_test:
        return run_self_test()

    out_path = None if args.no_write else args.out
    rc, report = audit_sscc(args.sscc_root.resolve(), out_path, run_env=not args.no_env_audit)
    t = report["totals"]
    print(
        f"LEAN_AXIOMS_AUDIT={report['status']} "
        f"modules={t['modules']} files={t['files_checked']} loc={t['total_loc']} "
        f"theorems={t['total_theorems_lemmas']} (public={t['public_theorems_lemmas']}, "
        f"private={t['private_theorems_lemmas']}) "
        f"print_axioms={t['print_axioms_checked']}/{t['public_theorems_lemmas']} "
        f"env_thms={t['env_thm_constants_checked']} env_defs={t['env_def_constants_checked']} "
        f"custom_axioms={t['env_custom_axioms_declared']} disallowed={t['print_axioms_disallowed']}/{t['env_disallowed_axioms']} "
        f"c12_hits={t['forbidden_token_hits']} enc_issues={t['encoding_issues']} diag={t['lean_warnings_or_errors']}"
    )
    if out_path is not None:
        print(f"Wrote: {out_path}")
    if rc != 0:
        print("FAILURES:", json.dumps(report["failures"], indent=2))
    return rc


if __name__ == "__main__":
    sys.exit(main())
