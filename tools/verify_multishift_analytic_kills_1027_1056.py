#!/usr/bin/env python3
"""
Standalone Reproducible Exact Multi-Shift Analytic Kill Verifier for Fonollosa n = 11
Moduli N in [1027 .. 1056] (CPU-only, zero external dependencies, zero bare asserts).

For a Fonollosa set A subset Z_N of size n = 11 and any divisor d | N (with q = N / d),
translation invariance of ValidFonSet implies that for EVERY occupied residue class r0
(c[r0] >= 1), shifting A by -a0 (for some a0 in A with a0 == r0 mod d) and deleting 0
yields a 10-element multiset B mod d whose subset-sum multiplicities N_s(r0) MUST satisfy
max_s N_s(r0) <= q.

This verifier enumerates ALL size-11 histograms c in Z_d^11 (canonicalized strictly by
exact cyclic translation so c[0] = max(c), and filtered only by the exact fiber-pigeonhole
upper bound on max(c)) and checks whether ANY histogram survives ALL occupied shifts r0.
A return count of multi_shift_survivors == 0 is an exact exhaustive CPU certificate that
no ValidFonSet(N, 11) exists (zero GPU nodes required).

QPU = false | clay_proof = 0 | uploaded = false | 0 bare asserts.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import sys
import time
from pathlib import Path
from typing import Dict, List, Tuple


def fiber_pigeonhole_cap(d: int, q: int, n_size: int = 11) -> int:
    for m in range(n_size, 0, -1):
        ceil_div = ((1 << (n_size - m)) + d - 1) // d
        if ceil_div * (1 << (m - 1)) <= q:
            return m
    return 0


def subset_sum_max_mod_d(hist: Tuple[int, ...], d: int, r0: int) -> int:
    dp = [0] * d
    dp[0] = 1
    for r in range(d):
        cnt = hist[(r + r0) % d] - (1 if r == 0 else 0)
        for _ in range(cnt):
            ndp = dp[:]
            for s in range(d):
                ndp[(s + r) % d] += dp[s]
            dp = ndp
    return max(dp)


def exact_multishift_check(N: int, d: int) -> Dict[str, object]:
    if N % d != 0:
        raise ValueError(f"d={d} does not divide N={N}")
    q = N // d
    cap = fiber_pigeonhole_cap(d, q, 11)
    t0 = time.perf_counter()

    total_hists = 0
    single_surv = 0
    multi_surv = 0
    max_surv_cap = 0

    def dfs(idx: int, rem: int, c0: int, cur: List[int]) -> None:
        nonlocal total_hists, single_surv, multi_surv, max_surv_cap
        if idx == d - 1:
            if rem <= c0:
                cur.append(rem)
                h = tuple(cur)
                total_hists += 1
                if subset_sum_max_mod_d(h, d, 0) <= q:
                    single_surv += 1
                    ok = True
                    for r0 in range(1, d):
                        if h[r0] > 0 and subset_sum_max_mod_d(h, d, r0) > q:
                            ok = False
                            break
                    if ok:
                        multi_surv += 1
                        if c0 > max_surv_cap:
                            max_surv_cap = c0
                cur.pop()
            return
        max_here = min(rem, c0)
        slots_left = d - 1 - idx
        min_here = max(0, rem - slots_left * c0)
        for v in range(min_here, max_here + 1):
            cur.append(v)
            dfs(idx + 1, rem - v, c0, cur)
            cur.pop()

    for c0 in range(1, cap + 1):
        if c0 * d < 11:
            continue
        dfs(1, 11 - c0, c0, [c0])

    dt = round(time.perf_counter() - t0, 3)
    return {
        "N": N,
        "d": d,
        "q": q,
        "fiber_pigeonhole_cap": cap,
        "canonical_histograms_checked": total_hists,
        "single_shift_survivors": single_surv,
        "multi_shift_survivors": multi_surv,
        "max_surviving_bucket_cap": max_surv_cap,
        "analytic_kill_zero_survivors": bool(multi_surv == 0),
        "elapsed_s": dt,
    }


def write_atomic_json(path: Path, payload: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(f"{path.suffix}.tmp.{os.getpid()}")
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2, sort_keys=True)
        f.write("\n")
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, path)


def main() -> int:
    ap = argparse.ArgumentParser(description="Verify exact multi-shift analytic kills for Fonollosa n=11.")
    ap.add_argument(
        "--out-json",
        type=str,
        default="",
        help="Optional path to write JSON receipt (read-only safe when omitted or directed outside repo).",
    )
    args = ap.parse_args()

    # The 7 discovered exact multi-shift analytic kills in [1027..1056] + 2 cap-drop controls (N=1032 d=8, N=1040 d=8)
    cases: List[Tuple[int, int, str]] = [
        (1027, 13, "LEAN_PROVED_PROOF_42"),
        (1032, 12, "CPU_EXACT_DP_WAVE33_TARGET"),
        (1037, 17, "CPU_EXACT_DP_WAVE33_TARGET_46_AGL_ORBITS"),
        (1040, 13, "CPU_EXACT_DP_WAVE33_TARGET"),
        (1044, 18, "CPU_EXACT_DP_WAVE33_TARGET"),
        (1045, 19, "CPU_EXACT_DP_WAVE33_TARGET"),
        (1050, 15, "CPU_EXACT_DP_WAVE33_TARGET"),
        (1032, 8, "CONTROL_CAP_DROP_8_TO_4_LEAN_PROVED_PROOF_43"),
        (1040, 8, "CONTROL_CAP_DROP_8_TO_4_LEAN_PROVED_PROOF_43"),
    ]

    t_all = time.perf_counter()
    rows = []
    kills = 0
    for N, d, status in cases:
        res = exact_multishift_check(N, d)
        res["formalization_status"] = status
        rows.append(res)
        if status.startswith(("LEAN_PROVED_PROOF_42", "CPU_EXACT_DP")):
            if not res["analytic_kill_zero_survivors"]:
                raise RuntimeError(f"Expected 0 multi-shift survivors on N={N} d={d}, got {res}")
            kills += 1
        else:
            if res["max_surviving_bucket_cap"] != 4:
                raise RuntimeError(f"Expected max_surv_cap=4 on control N={N} d={d}, got {res}")
        print(
            f"  N={N:4d} d={d:2d} q={res['q']:3d} | p38_cap={res['fiber_pigeonhole_cap']} | "
            f"single={res['single_shift_survivors']:5d} multi={res['multi_shift_survivors']:4d} "
            f"max_cap={res['max_surviving_bucket_cap']} | {status} ({res['elapsed_s']:.2f}s)",
            flush=True,
        )

    payload = {
        "schema": "qforge.fonollosa.n11.multishift_analytic_kills.v1",
        "QPU": False,
        "clay_proof": 0,
        "uploaded": False,
        "bare_asserts": 0,
        "analytic_kills_verified": kills,
        "controls_verified": len(cases) - kills,
        "total_elapsed_s": round(time.perf_counter() - t_all, 3),
        "cases": rows,
    }

    if args.out_json:
        out_p = Path(args.out_json)
        write_atomic_json(out_p, payload)
        sha = hashlib.sha256(out_p.read_bytes()).hexdigest()
        print(f"MULTISHIFT_ANALYTIC_KILL_VERIFY_PASS kills={kills}/7 controls=2/2 out={out_p.name} sha256={sha}")
    else:
        print(f"MULTISHIFT_ANALYTIC_KILL_VERIFY_PASS kills={kills}/7 controls=2/2 elapsed_s={payload['total_elapsed_s']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
