#!/usr/bin/env python3
"""Reusable multi-process paired alternating benchmark runner & statistical module.

Implements Phase 5B Deliverable 4 statistical rigor (R11):
  - Pure Python 3.9+ stdlib (zero third-party dependencies).
  - Strict separation guard forbidding mixing `--runtime-counters-json` (or any
    instrumented run) with uninstrumented timing runs.
  - Deterministic paired alternating execution plans (`n >= 10` independent OS
    processes per configuration, interleaved `A_1, B_1, ..., A_n, B_n` or
    counterbalanced `A_1, B_1, B_2, A_2, ...` / Latin-rotated for `k >= 2` configs).
  - Optional Windows P-core / E-core affinity pinning and HT sibling-idle checks
    (pre and post) via `bench/awfy/win_proc.py` (graceful fallback on POSIX).
  - Paired statistical summaries:
      * Per-config geometric mean, median, mean, stdev, min, max, IQR.
      * Paired ratio (`candidate / baseline`) and paired speedup (`baseline / candidate`):
        geometric mean (exact `exp(mean(log(b_i / a_i)))`), median of paired ratios,
        exact paired Student-t 95% CI on log-ratios (exact regularized incomplete
        beta `t` quantile), and 10,000-resample fixed-seed bootstrap 95% CIs
        (both BCa with jackknife acceleration and percentile).
      * Suite-level paired geometric mean ratio / speedup via paired cluster bootstrap.

Run `--self-test` to execute built-in analytical unit tests (zero CPU load).
"""
from __future__ import annotations

import argparse
import json
import math
import random
import statistics
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Callable, Dict, List, Mapping, Optional, Sequence, Tuple

BENCH_DIR = Path(__file__).resolve().parent
AWFY_DIR = BENCH_DIR / "awfy"
if AWFY_DIR.is_dir() and str(AWFY_DIR) not in sys.path:
    sys.path.insert(0, str(AWFY_DIR))

try:
    import win_proc as _win_proc  # type: ignore[import-not-found]
except Exception:
    _win_proc = None

DEFAULT_MIN_PAIRS = 10
DEFAULT_BOOTSTRAP_RESAMPLES = 10_000
DEFAULT_BOOTSTRAP_SEED = 20261220

FORBIDDEN_TIMING_FLAGS: Tuple[str, ...] = (
    "--runtime-counters-json",
    "--mir-stats-json",
    "--mir-stats",
    "--dump-mir",
    "--dump-mir-after-each-pass",
    "--sscc-site-profile",
    "--sscc-tcb-audit-json",
)


# ---------------------------------------------------------------------------
# Strict instrumentation separation guards
# ---------------------------------------------------------------------------

def assert_uninstrumented_cmd(cmd: Sequence[str], *, label: str = "timing command") -> None:
    """Reject any command carrying counter/diagnostic instrumentation flags."""
    for tok in cmd:
        for bad in FORBIDDEN_TIMING_FLAGS:
            if tok == bad or tok.startswith(bad + "="):
                raise ValueError(
                    f"Refusing to mix instrumented flag {tok!r} into uninstrumented {label}"
                )


def assert_uninstrumented_flag(
    instrumented: bool, *, label: str = "timing series"
) -> None:
    """Reject explicitly flagged instrumented samples from timing statistics."""
    if instrumented:
        raise ValueError(
            f"Refusing to mix instrumented counter data into uninstrumented {label}"
        )


def assert_positive_finite(values: Sequence[float], *, label: str = "values") -> List[float]:
    if not values:
        raise ValueError(f"{label} must be non-empty")
    out: List[float] = []
    for i, raw in enumerate(values):
        val = float(raw)
        if not math.isfinite(val) or val <= 0.0:
            raise ValueError(f"{label}[{i}] must be positive and finite, got {raw!r}")
        out.append(val)
    return out


# ---------------------------------------------------------------------------
# Special functions (exact pure-stdlib normal & Student-t quantiles)
# ---------------------------------------------------------------------------

def normal_cdf(x: float) -> float:
    return 0.5 * (1.0 + math.erf(x / math.sqrt(2.0)))


def normal_ppf(p: float) -> float:
    """Acklam's rational approximation to the standard normal inverse CDF.

    Maximum relative error < 1.15e-9 on (0, 1).
    """
    if p <= 0.0 or p >= 1.0:
        raise ValueError(f"normal_ppf probability must be in (0, 1), got {p}")
    a = (
        -3.969683028665376e01,
        2.209460984245205e02,
        -2.759285104469687e02,
        1.383577518672690e02,
        -3.066479806614716e01,
        2.506628277459239e00,
    )
    b = (
        -5.447609879822406e01,
        1.615858368580409e02,
        -1.556989798598866e02,
        6.680131188771972e01,
        -1.328068155288572e01,
    )
    c = (
        -7.784894002430293e-03,
        -3.223964580411365e-01,
        -2.400758277161838e00,
        -2.549732539343734e00,
        4.374664141464968e00,
        2.938163982698783e00,
    )
    d = (
        7.784695709041462e-03,
        3.224671290700398e-01,
        2.445134137142996e00,
        3.754408661907416e00,
    )
    p_low = 0.02425
    p_high = 1.0 - p_low
    if p < p_low:
        q = math.sqrt(-2.0 * math.log(p))
        return (
            ((((c[0] * q + c[1]) * q + c[2]) * q + c[3]) * q + c[4]) * q + c[5]
        ) / ((((d[0] * q + d[1]) * q + d[2]) * q + d[3]) * q + 1.0)
    if p <= p_high:
        q = p - 0.5
        r = q * q
        return (
            (((((a[0] * r + a[1]) * r + a[2]) * r + a[3]) * r + a[4]) * r + a[5]) * q
        ) / (((((b[0] * r + b[1]) * r + b[2]) * r + b[3]) * r + b[4]) * r + 1.0)
    q = math.sqrt(-2.0 * math.log(1.0 - p))
    return -(
        ((((c[0] * q + c[1]) * q + c[2]) * q + c[3]) * q + c[4]) * q + c[5]
    ) / ((((d[0] * q + d[1]) * q + d[2]) * q + d[3]) * q + 1.0)


def _betacf(a: float, b: float, x: float) -> float:
    """Modified Lentz continued fraction for the regularized incomplete beta."""
    max_iter = 200
    eps = 3.0e-12
    fpmin = 1.0e-300
    qab = a + b
    qap = a + 1.0
    qam = a - 1.0
    c = 1.0
    d = 1.0 - qab * x / qap
    if abs(d) < fpmin:
        d = fpmin
    d = 1.0 / d
    h = d
    for m in range(1, max_iter + 1):
        m2 = 2 * m
        aa = m * (b - m) * x / ((qam + m2) * (a + m2))
        d = 1.0 + aa * d
        if abs(d) < fpmin:
            d = fpmin
        c = 1.0 + aa / c
        if abs(c) < fpmin:
            c = fpmin
        d = 1.0 / d
        h *= d * c
        aa = -(a + m) * (qab + m) * x / ((a + m2) * (qap + m2))
        d = 1.0 + aa * d
        if abs(d) < fpmin:
            d = fpmin
        c = 1.0 + aa / c
        if abs(c) < fpmin:
            c = fpmin
        d = 1.0 / d
        delta = d * c
        h *= delta
        if abs(delta - 1.0) < eps:
            break
    return h


def _betainc(a: float, b: float, x: float) -> float:
    """Regularized incomplete beta function I_x(a, b)."""
    if x <= 0.0:
        return 0.0
    if x >= 1.0:
        return 1.0
    bt = math.exp(
        math.lgamma(a + b)
        - math.lgamma(a)
        - math.lgamma(b)
        + a * math.log(x)
        + b * math.log(1.0 - x)
    )
    if x < (a + 1.0) / (a + b + 2.0):
        return bt * _betacf(a, b, x) / a
    return 1.0 - bt * _betacf(b, a, 1.0 - x) / b


def student_t_two_sided_tail(t_abs: float, df: int) -> float:
    """Exact two-sided p-value P(|T_df| >= t_abs)."""
    if df < 1:
        raise ValueError(f"df must be >= 1, got {df}")
    if t_abs <= 0.0:
        return 1.0
    x = df / (df + t_abs * t_abs)
    return _betainc(0.5 * df, 0.5, x)


def student_t_critical_95(df: int) -> float:
    """Exact two-sided 95% Student-t critical value t_{0.975, df} (tol ~1e-10)."""
    if df < 1:
        raise ValueError(f"df must be >= 1, got {df}")
    # Analytical closed form for df = 1 (Cauchy) and df = 2.
    if df == 1:
        return math.tan(0.5 * math.pi * (0.975 - 0.5) * 2.0)  # tan(0.475*pi)
    if df == 2:
        # P(|T_2| >= t) = 1 - t/sqrt(t^2+2) = 0.05 => t^2 = 2 * 0.95^2 / (1 - 0.95^2)
        return math.sqrt(2.0 * (0.95 * 0.95) / (1.0 - 0.95 * 0.95))
    lo = 1.95
    hi = max(15.0, math.sqrt(df / 0.005))
    while student_t_two_sided_tail(hi, df) > 0.05:
        hi *= 2.0
    for _ in range(90):
        mid = 0.5 * (lo + hi)
        if student_t_two_sided_tail(mid, df) > 0.05:
            lo = mid
        else:
            hi = mid
        if hi - lo < 1e-11:
            break
    return 0.5 * (lo + hi)


# ---------------------------------------------------------------------------
# Descriptive statistics & paired CI estimators
# ---------------------------------------------------------------------------

def geomean(values: Sequence[float]) -> float:
    vals = assert_positive_finite(values, label="geomean values")
    return math.exp(math.fsum(math.log(v) for v in vals) / len(vals))


def median(values: Sequence[float]) -> float:
    if not values:
        raise ValueError("median values must be non-empty")
    return float(statistics.median(values))


def _quantile_linear(sorted_vals: Sequence[float], q: float) -> float:
    n = len(sorted_vals)
    if n == 1:
        return float(sorted_vals[0])
    pos = max(0.0, min(1.0, q)) * (n - 1)
    lo = int(math.floor(pos))
    hi = min(n - 1, lo + 1)
    frac = pos - lo
    return float(sorted_vals[lo] * (1.0 - frac) + sorted_vals[hi] * frac)


def describe_samples(values: Sequence[float]) -> Dict[str, object]:
    vals = assert_positive_finite(values, label="samples")
    svals = sorted(vals)
    q1 = _quantile_linear(svals, 0.25)
    q3 = _quantile_linear(svals, 0.75)
    return {
        "n": len(vals),
        "geomean": round(geomean(vals), 6),
        "median": round(float(statistics.median(svals)), 6),
        "mean": round(float(statistics.fmean(vals)), 6),
        "stdev": round(float(statistics.stdev(vals)) if len(vals) >= 2 else 0.0, 6),
        "min": round(svals[0], 6),
        "max": round(svals[-1], 6),
        "iqr": round(q3 - q1, 6),
        "samples": [round(v, 6) for v in vals],
    }


def paired_log_t_ci95(
    baseline_vals: Sequence[float],
    candidate_vals: Sequence[float],
) -> Dict[str, object]:
    """Paired Student-t 95% CI on log-ratios d_i = ln(candidate_i / baseline_i)."""
    base = assert_positive_finite(baseline_vals, label="baseline_vals")
    cand = assert_positive_finite(candidate_vals, label="candidate_vals")
    if len(base) != len(cand):
        raise ValueError(f"Mismatched pair lengths: {len(base)} vs {len(cand)}")
    n = len(base)
    log_ratios = [math.log(c / b) for b, c in zip(base, cand)]
    mean_d = math.fsum(log_ratios) / n
    ratio_gm = math.exp(mean_d)
    speedup_gm = math.exp(-mean_d)
    if n < 2:
        return {
            "n_pairs": n,
            "df": 0,
            "mean_log_ratio": round(mean_d, 8),
            "stdev_log_ratio": 0.0,
            "se_log_ratio": 0.0,
            "t_crit_95": None,
            "ratio_geomean": round(ratio_gm, 6),
            "ratio_ci95": [round(ratio_gm, 6), round(ratio_gm, 6)],
            "speedup_geomean": round(speedup_gm, 6),
            "speedup_ci95": [round(speedup_gm, 6), round(speedup_gm, 6)],
        }
    var_d = math.fsum((d - mean_d) ** 2 for d in log_ratios) / (n - 1)
    sd_d = math.sqrt(max(0.0, var_d))
    se_d = sd_d / math.sqrt(n)
    t_crit = student_t_critical_95(n - 1)
    half = t_crit * se_d
    r_lo = math.exp(mean_d - half)
    r_hi = math.exp(mean_d + half)
    s_lo = math.exp(-(mean_d + half))
    s_hi = math.exp(-(mean_d - half))
    return {
        "n_pairs": n,
        "df": n - 1,
        "mean_log_ratio": round(mean_d, 8),
        "stdev_log_ratio": round(sd_d, 8),
        "se_log_ratio": round(se_d, 8),
        "t_crit_95": round(t_crit, 6),
        "ratio_geomean": round(ratio_gm, 6),
        "ratio_ci95": [round(r_lo, 6), round(r_hi, 6)],
        "speedup_geomean": round(speedup_gm, 6),
        "speedup_ci95": [round(s_lo, 6), round(s_hi, 6)],
    }


def _bootstrap_stat_ci95(
    data: Sequence[float],
    stat_fn: Callable[[Sequence[float]], float],
    *,
    resamples: int = DEFAULT_BOOTSTRAP_RESAMPLES,
    seed: int = DEFAULT_BOOTSTRAP_SEED,
    alpha: float = 0.05,
    method: str = "bca",
) -> Tuple[Tuple[float, float], Tuple[float, float], str]:
    """Return `(bca_or_chosen_ci, percentile_ci, method_used)` for `stat_fn(data)`."""
    n = len(data)
    theta_hat = stat_fn(data)
    if n < 2 or all(x == data[0] for x in data):
        pt = (theta_hat, theta_hat)
        return pt, pt, "degenerate"

    rng = random.Random(seed)
    boot: List[float] = []
    for _ in range(resamples):
        draw = [data[rng.randrange(n)] for _ in range(n)]
        boot.append(stat_fn(draw))
    boot.sort()

    lo_p = alpha * 0.5
    hi_p = 1.0 - lo_p
    pct_ci = (_quantile_linear(boot, lo_p), _quantile_linear(boot, hi_p))

    if method == "percentile":
        return pct_ci, pct_ci, "percentile"

    if method != "bca":
        raise ValueError(f"Unknown bootstrap method {method!r} (expected 'bca'|'percentile')")

    # BCa bias-correction z0
    less = sum(1 for v in boot if v < theta_hat)
    eq = sum(1 for v in boot if v == theta_hat)
    prop = (less + 0.5 * eq) / float(resamples)
    # Clamp only when strictly degenerate; fall back to percentile if extreme.
    if prop <= 1.0 / (resamples + 1.0) or prop >= resamples / (resamples + 1.0):
        return pct_ci, pct_ci, "percentile_fallback_z0"
    z0 = normal_ppf(prop)

    # Jackknife acceleration `a`
    jack: List[float] = []
    for i in range(n):
        loo = data[:i] + data[i + 1 :] if isinstance(data, list) else [data[j] for j in range(n) if j != i]
        jack.append(stat_fn(loo))
    j_mean = math.fsum(jack) / n
    diffs = [j_mean - jv for jv in jack]
    num = math.fsum(d * d * d for d in diffs)
    den = 6.0 * (math.fsum(d * d for d in diffs) ** 1.5)
    if den <= 1e-18 or not math.isfinite(num / den):
        return pct_ci, pct_ci, "percentile_fallback_accel"
    accel = num / den

    z_lo = normal_ppf(lo_p)
    z_hi = normal_ppf(hi_p)
    d1 = 1.0 - accel * (z0 + z_lo)
    d2 = 1.0 - accel * (z0 + z_hi)
    if d1 <= 0.0 or d2 <= 0.0:
        return pct_ci, pct_ci, "percentile_fallback_denom"
    a1 = normal_cdf(z0 + (z0 + z_lo) / d1)
    a2 = normal_cdf(z0 + (z0 + z_hi) / d2)
    a1 = min(1.0 - 1.0 / resamples, max(1.0 / resamples, a1))
    a2 = min(1.0 - 1.0 / resamples, max(1.0 / resamples, a2))
    if a1 > a2:
        a1, a2 = a2, a1
    bca_ci = (_quantile_linear(boot, a1), _quantile_linear(boot, a2))
    return bca_ci, pct_ci, "bca"


def bootstrap_paired_ci95(
    baseline_vals: Sequence[float],
    candidate_vals: Sequence[float],
    *,
    resamples: int = DEFAULT_BOOTSTRAP_RESAMPLES,
    seed: int = DEFAULT_BOOTSTRAP_SEED,
    method: str = "bca",
) -> Dict[str, object]:
    """Compute paired bootstrap 95% CIs on geometric mean ratio, median ratio, and speedup."""
    base = assert_positive_finite(baseline_vals, label="baseline_vals")
    cand = assert_positive_finite(candidate_vals, label="candidate_vals")
    if len(base) != len(cand):
        raise ValueError(f"Mismatched pair lengths: {len(base)} vs {len(cand)}")
    log_ratios = [math.log(c / b) for b, c in zip(base, cand)]
    ratios = [c / b for b, c in zip(base, cand)]

    def mean_fn(xs: Sequence[float]) -> float:
        return math.fsum(xs) / len(xs)

    def med_fn(xs: Sequence[float]) -> float:
        return float(statistics.median(xs))

    # Bootstrapping the linear mean on log-ratios is monotonic with exp(mean),
    # so BCa quantiles transform exactly via exp().
    bca_log, pct_log, log_method_used = _bootstrap_stat_ci95(
        log_ratios, mean_fn, resamples=resamples, seed=seed, method=method
    )
    _, pct_med_ratio, med_method_used = _bootstrap_stat_ci95(
        ratios, med_fn, resamples=resamples, seed=seed + 1, method="percentile"
    )
    ratio_bca = [round(math.exp(bca_log[0]), 6), round(math.exp(bca_log[1]), 6)]
    ratio_pct = [round(math.exp(pct_log[0]), 6), round(math.exp(pct_log[1]), 6)]
    speedup_bca = [round(math.exp(-bca_log[1]), 6), round(math.exp(-bca_log[0]), 6)]
    speedup_pct = [round(math.exp(-pct_log[1]), 6), round(math.exp(-pct_log[0]), 6)]
    med_ratio_pct = [round(pct_med_ratio[0], 6), round(pct_med_ratio[1], 6)]
    med_speedup_pct = [
        round(1.0 / pct_med_ratio[1], 6),
        round(1.0 / pct_med_ratio[0], 6),
    ]
    return {
        "resamples": resamples,
        "seed": seed,
        "method_requested": method,
        "method_used": log_method_used,
        "median_method_used": med_method_used,
        "ratio_ci95_bca": ratio_bca,
        "ratio_ci95_pct": ratio_pct,
        "median_ratio_ci95_pct": med_ratio_pct,
        "speedup_ci95_bca": speedup_bca,
        "speedup_ci95_pct": speedup_pct,
        "median_speedup_ci95_pct": med_speedup_pct,
    }


def summarize_paired_comparison(
    baseline_vals: Sequence[float],
    candidate_vals: Sequence[float],
    *,
    baseline_name: str = "baseline",
    candidate_name: str = "candidate",
    unit: str = "us",
    resamples: int = DEFAULT_BOOTSTRAP_RESAMPLES,
    seed: int = DEFAULT_BOOTSTRAP_SEED,
    min_pairs: int = DEFAULT_MIN_PAIRS,
    allow_underpowered: bool = False,
    instrumented_baseline: bool = False,
    instrumented_candidate: bool = False,
) -> Dict[str, object]:
    """Produce a full paired statistical comparison (`candidate` vs `baseline`)."""
    assert_uninstrumented_flag(instrumented_baseline, label=f"baseline ({baseline_name})")
    assert_uninstrumented_flag(instrumented_candidate, label=f"candidate ({candidate_name})")
    base = assert_positive_finite(baseline_vals, label=f"baseline ({baseline_name})")
    cand = assert_positive_finite(candidate_vals, label=f"candidate ({candidate_name})")
    if len(base) != len(cand):
        raise ValueError(
            f"Paired comparison requires equal lengths for {baseline_name} ({len(base)}) "
            f"and {candidate_name} ({len(cand)})"
        )
    n_pairs = len(base)
    if n_pairs < min_pairs and not allow_underpowered:
        raise ValueError(
            f"Underpowered paired comparison ({baseline_name} vs {candidate_name}): "
            f"n_pairs={n_pairs} < min_pairs={min_pairs}. Pass allow_underpowered=True only for smoke tests."
        )

    t_res = paired_log_t_ci95(base, cand)
    b_res = bootstrap_paired_ci95(base, cand, resamples=resamples, seed=seed, method="bca")
    pair_ratios = [c / b for b, c in zip(base, cand)]
    pair_speedups = [b / c for b, c in zip(base, cand)]
    med_ratio = float(statistics.median(pair_ratios))
    med_speedup = float(statistics.median(pair_speedups))

    return {
        "baseline_name": baseline_name,
        "candidate_name": candidate_name,
        "unit": unit,
        "n_pairs": n_pairs,
        "min_pairs_required": min_pairs,
        "underpowered": n_pairs < min_pairs,
        "bootstrap_resamples": resamples,
        "bootstrap_seed": seed,
        "bootstrap_method_used": b_res["method_used"],
        "baseline": describe_samples(base),
        "candidate": describe_samples(cand),
        "paired_ratio_cand_over_base": {
            "geomean": t_res["ratio_geomean"],
            "median": round(med_ratio, 6),
            "ci95_log_t": t_res["ratio_ci95"],
            "ci95_bootstrap_bca": b_res["ratio_ci95_bca"],
            "ci95_bootstrap_pct": b_res["ratio_ci95_pct"],
            "median_ci95_bootstrap_pct": b_res["median_ratio_ci95_pct"],
            "mean_log_ratio": t_res["mean_log_ratio"],
            "stdev_log_ratio": t_res["stdev_log_ratio"],
            "se_log_ratio": t_res["se_log_ratio"],
            "t_crit_95": t_res["t_crit_95"],
            "pair_ratios": [round(r, 6) for r in pair_ratios],
        },
        "paired_speedup_base_over_cand": {
            "geomean": t_res["speedup_geomean"],
            "median": round(med_speedup, 6),
            "ci95_log_t": t_res["speedup_ci95"],
            "ci95_bootstrap_bca": b_res["speedup_ci95_bca"],
            "ci95_bootstrap_pct": b_res["speedup_ci95_pct"],
            "median_ci95_bootstrap_pct": b_res["median_speedup_ci95_pct"],
        },
    }


def aggregate_suite_geomean_paired(
    per_bench_pairs: Mapping[str, Tuple[Sequence[float], Sequence[float]]],
    *,
    resamples: int = DEFAULT_BOOTSTRAP_RESAMPLES,
    seed: int = DEFAULT_BOOTSTRAP_SEED,
) -> Dict[str, object]:
    """Suite-level geometric mean ratio/speedup with paired within-benchmark bootstrap 95% CI."""
    if not per_bench_pairs:
        raise ValueError("per_bench_pairs must be non-empty")
    bench_logs: Dict[str, List[float]] = {}
    for name, (b_vals, c_vals) in sorted(per_bench_pairs.items()):
        base = assert_positive_finite(b_vals, label=f"{name}.baseline")
        cand = assert_positive_finite(c_vals, label=f"{name}.candidate")
        if len(base) != len(cand):
            raise ValueError(f"{name}: mismatched lengths {len(base)} vs {len(cand)}")
        bench_logs[name] = [math.log(c / b) for b, c in zip(base, cand)]

    k = len(bench_logs)
    bench_means = [math.fsum(logs) / len(logs) for logs in bench_logs.values()]
    suite_log = math.fsum(bench_means) / k
    suite_ratio = math.exp(suite_log)
    suite_speedup = math.exp(-suite_log)

    rng = random.Random(seed)
    boot_logs: List[float] = []
    bench_list = list(bench_logs.values())
    for _ in range(resamples):
        acc = 0.0
        for logs in bench_list:
            n = len(logs)
            acc += math.fsum(logs[rng.randrange(n)] for _ in range(n)) / n
        boot_logs.append(acc / k)
    boot_logs.sort()
    lo_log = _quantile_linear(boot_logs, 0.025)
    hi_log = _quantile_linear(boot_logs, 0.975)

    # Also compute benchmark-level log-t CI across benchmarks (useful when k >= 2).
    if k >= 2:
        var_b = math.fsum((m - suite_log) ** 2 for m in bench_means) / (k - 1)
        se_b = math.sqrt(max(0.0, var_b)) / math.sqrt(k)
        half_b = student_t_critical_95(k - 1) * se_b
        across_bench_t_ratio = [round(math.exp(suite_log - half_b), 6), round(math.exp(suite_log + half_b), 6)]
        across_bench_t_speedup = [round(math.exp(-(suite_log + half_b)), 6), round(math.exp(-(suite_log - half_b)), 6)]
    else:
        across_bench_t_ratio = [round(suite_ratio, 6), round(suite_ratio, 6)]
        across_bench_t_speedup = [round(suite_speedup, 6), round(suite_speedup, 6)]

    return {
        "n_benchmarks": k,
        "benchmarks": sorted(bench_logs.keys()),
        "resamples": resamples,
        "seed": seed,
        "ratio_cand_over_base": {
            "geomean": round(suite_ratio, 6),
            "ci95_within_bench_bootstrap_pct": [round(math.exp(lo_log), 6), round(math.exp(hi_log), 6)],
            "ci95_across_bench_log_t": across_bench_t_ratio,
        },
        "speedup_base_over_cand": {
            "geomean": round(suite_speedup, 6),
            "ci95_within_bench_bootstrap_pct": [round(math.exp(-hi_log), 6), round(math.exp(-lo_log), 6)],
            "ci95_across_bench_log_t": across_bench_t_speedup,
        },
    }


def format_ratio_ci(
    summary: Mapping[str, object],
    *,
    kind: str = "ratio",
    ci: str = "bca",
    digits: int = 3,
) -> str:
    """Format e.g. `1.234x [1.210, 1.258]` from a `summarize_paired_comparison` dict."""
    if kind == "ratio":
        block = summary["paired_ratio_cand_over_base"]
    elif kind == "speedup":
        block = summary["paired_speedup_base_over_cand"]
    else:
        raise ValueError(f"Unknown kind {kind!r} (expected 'ratio'|'speedup')")
    val = float(block["geomean"])
    if ci == "bca":
        lo, hi = block["ci95_bootstrap_bca"]
    elif ci == "pct":
        lo, hi = block["ci95_bootstrap_pct"]
    elif ci == "log_t":
        lo, hi = block["ci95_log_t"]
    else:
        raise ValueError(f"Unknown ci {ci!r} (expected 'bca'|'pct'|'log_t')")
    return f"{val:.{digits}f}x [{float(lo):.{digits}f}, {float(hi):.{digits}f}]"


# ---------------------------------------------------------------------------
# Deterministic paired alternating execution plan & multi-process runner
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class ScheduledSlot:
    global_index: int
    pair_index: int
    position_in_pair: int
    config_id: str


def build_paired_schedule(
    config_ids: Sequence[str],
    n_pairs: int,
    *,
    order: str = "counterbalanced",
    min_pairs: int = DEFAULT_MIN_PAIRS,
    allow_underpowered: bool = False,
) -> List[ScheduledSlot]:
    """Build a deterministic paired alternating multi-process execution plan.

    Modes:
      - `fixed`: `C_0, C_1, ..., C_{k-1}` repeated `n_pairs` times (exact `A_1, B_1, ..., A_n, B_n`).
      - `counterbalanced` (default): for `k == 2`, alternates `(A, B)` and `(B, A)` across
        pairs to cancel linear thermal/frequency drift; for `k > 2`, rotates cyclically
        by `pair_index % k` (balanced Latin ordering).
    """
    ids = list(config_ids)
    if len(ids) < 2:
        raise ValueError("Paired schedule requires at least 2 distinct configs")
    if len(set(ids)) != len(ids):
        raise ValueError(f"Duplicate config_ids in paired schedule: {ids}")
    if n_pairs < min_pairs and not allow_underpowered:
        raise ValueError(
            f"n_pairs={n_pairs} < min_pairs={min_pairs}; pass allow_underpowered=True for smoke tests"
        )
    if order not in ("fixed", "counterbalanced"):
        raise ValueError(f"Unknown schedule order {order!r} (expected 'fixed'|'counterbalanced')")

    k = len(ids)
    slots: List[ScheduledSlot] = []
    g = 0
    for p in range(n_pairs):
        if order == "fixed":
            seq = ids
        elif k == 2:
            seq = ids if (p % 2 == 0) else [ids[1], ids[0]]
        else:
            shift = p % k
            seq = ids[shift:] + ids[:shift]
        for pos, cid in enumerate(seq):
            slots.append(
                ScheduledSlot(
                    global_index=g,
                    pair_index=p,
                    position_in_pair=pos,
                    config_id=cid,
                )
            )
            g += 1
    return slots


def select_pinned_core(
    *,
    core_profile: str = "p_core",
    explicit_cpu: Optional[int] = None,
    max_sibling_util_pct: float = 5.0,
) -> Dict[str, object]:
    """Select a pinned CPU using `bench/awfy/win_proc.py` when available on Windows."""
    if _win_proc is None or sys.platform != "win32" or core_profile in ("", "none", "off"):
        return {
            "profile": "none",
            "cpu_index": None,
            "mask": None,
            "mask_hex": None,
            "efficiency_class": None,
            "sibling_cpus": [],
            "cpu_util_pct": None,
            "sibling_util_pct": None,
            "sibling_idle_ok": None,
            "max_sibling_util_threshold_pct": max_sibling_util_pct,
        }
    sel = _win_proc.select_core_for_profile(
        core_profile,
        explicit_cpu=explicit_cpu,
        max_sibling_util_pct=max_sibling_util_pct,
    )
    out = sel.to_dict()
    out["mask"] = sel.mask
    return out


def sample_post_sibling_idle(core_info: Mapping[str, object]) -> Dict[str, object]:
    """Verify sibling HT utilization remained idle after a paired timing batch."""
    out = dict(core_info)
    sibs = out.get("sibling_cpus") or []
    thr = float(out.get("max_sibling_util_threshold_pct", 5.0))
    pre_ok = out.get("sibling_idle_ok")
    post_util: Optional[float] = None
    combined_ok: Optional[bool] = pre_ok if isinstance(pre_ok, bool) else None
    if _win_proc is not None and sys.platform == "win32" and sibs:
        util_after = _win_proc.sample_cpu_utilization(window_ms=150)
        vals = [util_after[int(s)] for s in sibs if int(s) in util_after]
        if vals:
            post_util = round(max(vals), 2)
            combined_ok = bool((pre_ok is not False) and post_util <= thr)
    out["sibling_util_pct_post"] = post_util
    out["sibling_idle_ok_combined"] = combined_ok
    out.pop("mask", None)
    return out


def run_paired_alternating(
    configs: Mapping[str, Sequence[str]],
    *,
    cwd: Path,
    parse_value: Callable[[str, str, str], float],
    n_pairs: int = DEFAULT_MIN_PAIRS,
    order: str = "counterbalanced",
    unit: str = "us",
    env: Optional[Mapping[str, str]] = None,
    timeout_sec: float = 300.0,
    core_profile: str = "p_core",
    explicit_cpu: Optional[int] = None,
    max_sibling_util_pct: float = 5.0,
    cooldown_ms: float = 0.0,
    min_pairs: int = DEFAULT_MIN_PAIRS,
    allow_underpowered: bool = False,
    label_prefix: str = "paired",
    progress_cb: Optional[Callable[[ScheduledSlot, float, bool], None]] = None,
) -> Dict[str, object]:
    """Execute independent OS processes in paired alternating order and capture samples.

    Strictly forbids any `--runtime-counters-json` / MIR dump flags in `configs`.
    """
    for cid, cmd in configs.items():
        assert_uninstrumented_cmd(cmd, label=f"{label_prefix}:{cid}")

    config_ids = list(configs.keys())
    schedule = build_paired_schedule(
        config_ids,
        n_pairs,
        order=order,
        min_pairs=min_pairs,
        allow_underpowered=allow_underpowered,
    )
    core_info = select_pinned_core(
        core_profile=core_profile,
        explicit_cpu=explicit_cpu,
        max_sibling_util_pct=max_sibling_util_pct,
    )
    mask: Optional[int] = core_info.get("mask") if isinstance(core_info.get("mask"), int) else None

    by_config: Dict[str, List[float]] = {cid: [] for cid in config_ids}
    rss_by_config: Dict[str, List[Optional[int]]] = {cid: [] for cid in config_ids}
    slot_rows: List[Dict[str, object]] = []

    for slot in schedule:
        cmd = configs[slot.config_id]
        run_label = f"{label_prefix}[p={slot.pair_index},pos={slot.position_in_pair},{slot.config_id}]"
        if _win_proc is not None and sys.platform == "win32":
            res = _win_proc.run_process(
                cmd,
                cwd=cwd,
                env=env,
                timeout_sec=timeout_sec,
                label=run_label,
                cpu_affinity_mask=mask,
                measure_job_rss=False,
            )
            stdout, stderr = res.stdout, res.stderr
            peak_rss = res.peak_rss_bytes
            aff_ok = res.affinity_verified
            aff_mask_hex = res.verified_affinity_mask_hex
            elapsed = res.elapsed_sec
        else:
            import subprocess

            t0 = time.perf_counter()
            proc = subprocess.run(
                list(cmd),
                cwd=str(cwd),
                env=dict(env) if env is not None else None,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=timeout_sec,
            )
            elapsed = time.perf_counter() - t0
            if proc.returncode != 0:
                raise RuntimeError(
                    f"{run_label} failed (exit={proc.returncode}):\n"
                    f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
                )
            stdout, stderr = proc.stdout, proc.stderr
            peak_rss = None
            aff_ok = True
            aff_mask_hex = None

        val = float(parse_value(stdout, stderr, run_label))
        if not math.isfinite(val) or val <= 0.0:
            raise ValueError(f"{run_label} parsed non-positive/non-finite metric: {val!r}")

        by_config[slot.config_id].append(val)
        rss_by_config[slot.config_id].append(peak_rss)
        slot_rows.append(
            {
                "global_index": slot.global_index,
                "pair_index": slot.pair_index,
                "position_in_pair": slot.position_in_pair,
                "config_id": slot.config_id,
                "value": round(val, 6),
                "unit": unit,
                "wall_sec": round(elapsed, 6),
                "peak_rss_bytes": peak_rss,
                "affinity_verified": aff_ok,
                "verified_affinity_mask_hex": aff_mask_hex,
            }
        )
        if progress_cb is not None:
            progress_cb(slot, val, aff_ok)
        if cooldown_ms > 0.0:
            time.sleep(cooldown_ms / 1000.0)

    final_core = sample_post_sibling_idle(core_info)
    return {
        "n_pairs": n_pairs,
        "order": order,
        "unit": unit,
        "instrumented": False,
        "cpu_affinity": final_core,
        "all_affinity_verified": all(bool(r["affinity_verified"]) for r in slot_rows),
        "values_by_config": by_config,
        "peak_rss_bytes_by_config": rss_by_config,
        "slots": slot_rows,
    }


# ---------------------------------------------------------------------------
# Built-in analytical self-tests
# ---------------------------------------------------------------------------

def _run_self_test() -> int:
    # 1. Exact Student-t 95% critical values (published reference table).
    t_refs = {
        1: 12.7062047364,
        2: 4.3026527297,
        5: 2.5705818356,
        9: 2.2621571628,
        10: 2.2281388520,
        19: 2.0930240544,
        29: 2.0452296421,
        100: 1.9839715184,
    }
    for df, expected in t_refs.items():
        got = student_t_critical_95(df)
        assert abs(got - expected) < 1e-6, f"t_crit({df}): got {got}, expected {expected}"

    # 2. normal_ppf round-trip via normal_cdf.
    for p in (0.001, 0.025, 0.1, 0.5, 0.9, 0.975, 0.999):
        z = normal_ppf(p)
        p_back = normal_cdf(z)
        assert abs(p_back - p) < 1e-7, f"normal_ppf({p}) round-trip error: {p_back}"

    # 3. Exact paired ratio / speedup symmetry and zero-variance degeneracy.
    base_const = [100.0] * 10
    cand_const = [50.0] * 10
    s_const = summarize_paired_comparison(base_const, cand_const, min_pairs=10)
    assert s_const["paired_ratio_cand_over_base"]["geomean"] == 0.5
    assert s_const["paired_ratio_cand_over_base"]["ci95_log_t"] == [0.5, 0.5]
    assert s_const["paired_ratio_cand_over_base"]["ci95_bootstrap_bca"] == [0.5, 0.5]
    assert s_const["paired_speedup_base_over_cand"]["geomean"] == 2.0
    assert s_const["paired_speedup_base_over_cand"]["ci95_log_t"] == [2.0, 2.0]
    assert s_const["bootstrap_method_used"] == "degenerate"

    # 4. Paired advantage: shared additive drift across pairs cancels in paired log-ratio CI.
    base_drifted = [100.0 * (1.0 + 0.08 * i) for i in range(12)]
    cand_drifted = [80.0 * (1.0 + 0.08 * i) * (1.005 if i % 2 == 0 else 0.995) for i in range(12)]
    s_pair = summarize_paired_comparison(base_drifted, cand_drifted, min_pairs=10, resamples=10_000, seed=7)
    r_gm = s_pair["paired_ratio_cand_over_base"]["geomean"]
    lo_t, hi_t = s_pair["paired_ratio_cand_over_base"]["ci95_log_t"]
    lo_bca, hi_bca = s_pair["paired_ratio_cand_over_base"]["ci95_bootstrap_bca"]
    lo_pct, hi_pct = s_pair["paired_ratio_cand_over_base"]["ci95_bootstrap_pct"]
    assert abs(r_gm - 0.8) < 0.005, f"unexpected ratio geomean: {r_gm}"
    assert lo_t <= r_gm <= hi_t and (hi_t - lo_t) < 0.02
    assert lo_bca <= r_gm <= hi_bca and (hi_bca - lo_bca) < 0.02
    assert lo_pct <= r_gm <= hi_pct and (hi_pct - lo_pct) < 0.02

    # 5. Strict separation & underpowered guards.
    for bad_cmd in (
        ["talqor.exe", "build", "x.tq", "--runtime-counters-json"],
        ["prog.exe", "--mir-stats-json"],
        ["prog.exe", "--dump-mir"],
    ):
        try:
            assert_uninstrumented_cmd(bad_cmd)
            raise AssertionError(f"Expected ValueError for {bad_cmd}")
        except ValueError:
            pass
    try:
        summarize_paired_comparison([1.0] * 10, [2.0] * 10, instrumented_candidate=True)
        raise AssertionError("Expected ValueError for instrumented_candidate=True")
    except ValueError:
        pass
    try:
        summarize_paired_comparison([1.0] * 5, [2.0] * 5, min_pairs=10)
        raise AssertionError("Expected ValueError for underpowered n=5")
    except ValueError:
        pass

    # 6. Schedule balance checks.
    sched2 = build_paired_schedule(["A", "B"], 10, order="counterbalanced")
    assert len(sched2) == 20
    assert [s.config_id for s in sched2[:4]] == ["A", "B", "B", "A"]
    assert sum(1 for s in sched2 if s.config_id == "A" and s.position_in_pair == 0) == 5
    assert sum(1 for s in sched2 if s.config_id == "B" and s.position_in_pair == 0) == 5

    sched5 = build_paired_schedule(["t0", "t1", "t2", "t3", "t4"], 10, order="counterbalanced")
    assert len(sched5) == 50
    for cid in ("t0", "t1", "t2", "t3", "t4"):
        pos_counts = [sum(1 for s in sched5 if s.config_id == cid and s.position_in_pair == p) for p in range(5)]
        assert pos_counts == [2, 2, 2, 2, 2], f"Unbalanced Latin positions for {cid}: {pos_counts}"

    sched_fixed = build_paired_schedule(["A", "B"], 10, order="fixed")
    assert [s.config_id for s in sched_fixed[:4]] == ["A", "B", "A", "B"]

    # 7. Suite-level aggregation.
    agg = aggregate_suite_geomean_paired(
        {
            "b1": ([100.0] * 10, [50.0] * 10),
            "b2": ([100.0] * 10, [200.0] * 10),
        },
        resamples=2000,
        seed=11,
    )
    assert abs(agg["ratio_cand_over_base"]["geomean"] - 1.0) < 1e-6
    assert abs(agg["speedup_base_over_cand"]["geomean"] - 1.0) < 1e-6

    # 8. Formatter sanity.
    txt = format_ratio_ci(s_pair, kind="speedup", ci="bca", digits=3)
    assert "x [" in txt and "]" in txt

    # 9. Determinism check (same seed -> identical bootstrap CI).
    s_pair2 = summarize_paired_comparison(base_drifted, cand_drifted, min_pairs=10, resamples=10_000, seed=7)
    assert s_pair["paired_ratio_cand_over_base"]["ci95_bootstrap_bca"] == s_pair2["paired_ratio_cand_over_base"]["ci95_bootstrap_bca"]

    # 10. Real non-trivial skewness check (BCa succeeds on log-normal noisy pairs).
    rng = random.Random(123)
    base_sk = [100.0 + rng.expovariate(0.1) for _ in range(15)]
    cand_sk = [b * math.exp(0.2 + rng.gauss(0.0, 0.12)) for b in base_sk]
    s_sk = summarize_paired_comparison(base_sk, cand_sk, min_pairs=10, resamples=10_000, seed=99)
    assert s_sk["bootstrap_method_used"] == "bca", s_sk["bootstrap_method_used"]
    r_lo_b, r_hi_b = s_sk["paired_ratio_cand_over_base"]["ci95_bootstrap_bca"]
    r_gm_sk = s_sk["paired_ratio_cand_over_base"]["geomean"]
    assert r_lo_b < r_gm_sk < r_hi_b

    print("stats_paired_ci self-test: PASS (10/10 checks)")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Multi-process paired alternating runner & 95% CI statistical engine."
    )
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="Run built-in analytical unit tests (zero external processes).",
    )
    parser.add_argument(
        "--compare-json",
        default="",
        help=(
            "Optional JSON file {'baseline': [...], 'candidate': [...], "
            "'baseline_name': ..., 'candidate_name': ..., 'unit': ...} to summarize."
        ),
    )
    parser.add_argument("--resamples", type=int, default=DEFAULT_BOOTSTRAP_RESAMPLES)
    parser.add_argument("--seed", type=int, default=DEFAULT_BOOTSTRAP_SEED)
    parser.add_argument("--min-pairs", type=int, default=DEFAULT_MIN_PAIRS)
    parser.add_argument("--allow-underpowered", action="store_true")
    args = parser.parse_args()

    if args.self_test:
        return _run_self_test()
    if args.compare_json:
        raw = json.loads(Path(args.compare_json).read_text(encoding="utf-8"))
        summary = summarize_paired_comparison(
            raw["baseline"],
            raw["candidate"],
            baseline_name=raw.get("baseline_name", "baseline"),
            candidate_name=raw.get("candidate_name", "candidate"),
            unit=raw.get("unit", "us"),
            resamples=args.resamples,
            seed=args.seed,
            min_pairs=args.min_pairs,
            allow_underpowered=args.allow_underpowered,
            instrumented_baseline=bool(raw.get("instrumented_baseline", False)),
            instrumented_candidate=bool(raw.get("instrumented_candidate", False)),
        )
        print(json.dumps(summary, indent=2))
        return 0
    parser.print_help()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
