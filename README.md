# qforge-lab-fonollosa-n11-analytic-1028

[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

Pure Lean 4.36 formalizations that raise the Fonollosa lower bound to `N_min(11) >= 1028` and prove a universal mod-8 multi-shift cap `c_8 <= 4` for all `q <= 133`, bundled with an RO-safe Comparator and an exact CPU multi-shift DP verifier that keeps Wave 33 CPU discoveries clearly labeled and separate from the Lean-proved `N = 1027` kill. Classical / formal math only; no quantum hardware used.

## Key results

| Claim | Framing | Value | Source |
| --- | --- | --- | --- |
| Proof #42 | Lean theorem | `∀ A, ValidFonSet 1027 11 A → False` ⇒ `N_min(11) >= 1028` | `lean/Cobalt_N1027AnalyticKill_And_Mod13Midpoint.lean` |
| Proof #43 | Lean theorem | `∀ q ≤ 133, ∀ r < 8, c_8(A,r) ≤ 4` on `ValidFonSet (8*q) 11` | `lean/Cobalt_Mod8MultiShiftCap4_Q133.lean` |
| Lean suite | EXACT | `#39..#43` all `LEAN_OK_NANODA_OK`; axioms ⊆ `{propext, Classical.choice, Quot.sound}`; no `sorry`; no `native_decide` | `lean436-check.sh` + nanoda logs |
| Comparator | EXACT | Repo lean dir `5/5` verified nanoda; full `verify_carbon` `43/43`, `taint_bits = 0`, selftest `34` | `tools/lean_comparator_v3_1_anneal_gates.py` |
| Multi-shift DP | EXACT | `7/7` analytic kills in `[1027..1056]` + `2/2` Proof #43 controls | `tools/verify_multishift_analytic_kills_1027_1056.py` |
| Separation | labeling | `N=1027` = Lean `#42`; `1032,1037,1040,1044,1045,1050` = CPU-exact-DP Wave 33 targets | receipt + README |
| MED-1 | disclosure | `#41` documents CUDA 8-lane `uint64_t |=` vs Lean 4-lane `uint32_t` pack as Wave 33 MED-1 | `#41` README row |

## How to verify

```bash
export CUDA_VISIBLE_DEVICES=""
# Lean #39..#43 (requires lean436-check.sh)
for f in lean/Carbon_*.lean lean/Cobalt_*.lean; do
  lean436-check.sh "$f"
done

# RO-safe Comparator (YAML writes only beside out JSON)
python3 -B -c "
from pathlib import Path
import sys
sys.path.insert(0, 'tools')
import lean_comparator_v3_1_anneal_gates as cmp
print(cmp.audit_directory(Path('lean'), Path('/path/to/out/audit.json')))
"

# Exact multi-shift DP (~25s); -B and -B -O agree on counts
python3 -B tools/verify_multishift_analytic_kills_1027_1056.py
python3 -B -O tools/verify_multishift_analytic_kills_1027_1056.py

# Hardened ring driver, N=1027 only (0.0s, zero CUDA)
python3 -B tools/c36_fon11_pinned_ring_driver_v5_1.py --n-start 1027 --n-end 1027 --out-dir /path/to/out
```

## Layout

- `lean/` — proofs `#39..#43` and bundled nanoda/lean436 logs
- `formalization_manifests/` — Comparator YAML sidecars
- `tools/` — Comparator v3.2, multi-shift verifier, Fonollosa ring driver
- `receipts/` — sealed multi-shift JSON
- `LICENSE`, `SHA256SUMS.txt`

## Scope and limits

- Classical / formal mathematics only; no quantum hardware used.
- `#42` kills `N = 1027` (so `N_min(11) >= 1028`); it does not settle the exact `N_min(11)`. The follow-up repo raises the Lean bound to 1038; Sitjar's paper bound (1127) is stronger than both.
- Wave 33 CPU DP kills beyond 1027 are **not** Lean theorems in this repo; they are labeled CPU-exact-DP targets.
- `#41` MED-1 (4-lane vs 8-lane pack) is disclosed and not silently equated to the CUDA path.
- Comparator v3.2 writes `*.formalization.yaml` next to the chosen out JSON, not into read-only source trees.

## Literature context (added 2026-12-09)

- **Stronger paper bound.** P. Sitjar, "A lower bound and the cases n = 8, 9 of Fonollosa's minimum-modulus conjecture", Zenodo, 2026-11-14, [doi:10.5281/zenodo.24228247](https://doi.org/10.5281/zenodo.24228247). For n ≥ 5 it proves N ≥ 2^(n-1) + max(2n−2, ⌈(2^(n-1)−1)/(n−1)⌉). For n = 11, Prop. 3.1 gives N_min(11) ≥ 1042 and Theorem C gives **N_min(11) ≥ 1127**. This is a paper proof. It is not formalized in Lean and, as far as we know, not peer-reviewed.
- **Conjectured value.** Fonollosa ([arXiv:2607.08366](https://arxiv.org/abs/2607.08366)) conjectures f(11) = 2040. The super-increasing set gives the matching upper bound. Minimality is an open conjecture.
- **Update (2026-12-09).** Sitjar's `N_min(11) >= 1127` is now machine-checked in Lean (proof #51, dual-kernel) in [`qforge-lab-carbon-lean-c34prep`](https://github.com/cloudseedingtechnologies-ux/qforge-lab-carbon-lean-c34prep). The Lean content of this repo is superseded for `n = 11` by that theorem; the math is Sitjar's.
- **Update (2026-12-09, later).** A sharper bound, `N_min(11) >= 1151` (refining Sitjar's Theorem C argument), is Lean-checked as proof #53 in [`qforge-lab-fonollosa-sharper-than-sitjar-lean53`](https://github.com/cloudseedingtechnologies-ux/qforge-lab-fonollosa-sharper-than-sitjar-lean53) and the carbon-lean vault. The exact value remains open (conjectured 2040).
- **Update (2026-12-10).** The bound is now `N_min(11) >= 1155` (Lean proof #54, a layered refinement of Sitjar's Theorem C argument), in [`qforge-lab-w36-rlayer-1155-and-z127-exact-d18`](https://github.com/cloudseedingtechnologies-ux/qforge-lab-w36-rlayer-1155-and-z127-exact-d18) and the carbon-lean vault (55/55). The exact value remains open (conjectured 2040).
- **What this repo adds.** Our contribution is a **machine-checked** lower bound: Lean 4.36 plus the independent `nanoda_bin` kernel, standard axioms only. The bound proved here is **weaker** than Sitjar's paper bound. The per-modulus "open" values below 1127 are open only for this Lean chain, not in the literature.

## Related repos

- [qforge-lab-c35-grand-closure-coset-lse-700k](https://github.com/cloudseedingtechnologies-ux/qforge-lab-c35-grand-closure-coset-lse-700k) — C35 700k Coset-LSE closure (this flagship live-silicon pack)
- [qforge-lab-fonollosa-n11-analytic-1038-lean50](https://github.com/cloudseedingtechnologies-ux/qforge-lab-fonollosa-n11-analytic-1038-lean50) — follow-up: proofs `#44..#50`, Lean `N_min(11) >= 1038`, 50/50 dual-kernel vault
- [qforge-lab-nonabelian-2bga-w8-sl2f8-z127](https://github.com/cloudseedingtechnologies-ux/qforge-lab-nonabelian-2bga-w8-sl2f8-z127) — EXACT `d >= 20` on `[[762,30]]` and related 2BGA bounds
- [qforge-lab-zerospill-sm86-gpu-engines](https://github.com/cloudseedingtechnologies-ux/qforge-lab-zerospill-sm86-gpu-engines) — zero-spill sm_86 decoder engines
- [qforge-lab-carbon-lean-c34prep](https://github.com/cloudseedingtechnologies-ux/qforge-lab-carbon-lean-c34prep) — Carbon/Cobalt Lean 4.36 dual-kernel proof suite (#1–#50)
- [qforge-lab-fonollosa-n10-closure-1016](https://github.com/cloudseedingtechnologies-ux/qforge-lab-fonollosa-n10-closure-1016) — Fonollosa `N_min(10)=1016` conditional settlement
- [qforge-lab-bb-codes](https://github.com/cloudseedingtechnologies-ux/qforge-lab-bb-codes) / [qforge-lab-bb-circuits](https://github.com/cloudseedingtechnologies-ux/qforge-lab-bb-circuits) — bivariate-bicycle audit tooling
- [qforge-lab-starlight-30q-frobenius-v164](https://github.com/cloudseedingtechnologies-ux/qforge-lab-starlight-30q-frobenius-v164) — classical <=30q Frobenius + V164 post-processing

## License

MIT License. See [LICENSE](LICENSE). Copyright (c) 2026 Cloud Seeding Technologies.
