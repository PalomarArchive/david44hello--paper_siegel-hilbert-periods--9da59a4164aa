# All-Prime Mumford–Tate and Grothendieck's Period Conjecture Hold for Siegel and Hilbert–Asai Motives; Kurokawa's Degree Equals 11 with Sharp *L*-Value Thresholds

Author: Dave Goel

- **Zenodo (durable all-versions Concept DOI):** <https://doi.org/10.5281/zenodo.25165241> (`v1.23` record: `10.5281/zenodo.25165242`)
- **Hexagon:** `hexagon:2612.01795` (<https://hexagonmath.org/2612.01795>)
- **Lean 4 snapshot referenced in Page-1 Footnote 1:** <https://github.com/david44hello/paper_siegel-hilbert-periods/tree/v1.10>

## Paper (`v1.23`)

- **Standalone paper (`v1.23`, 40 pages, 3 figures, 1 summary table, dated December 13, 2026):**
  - Proves the all-prime Mumford–Tate conjecture and Grothendieck's period conjecture for genuine genus-2 Siegel spin motives (with odd-prime monodromy independent of 2-adic preprints; transcendence degree `11` for Kurokawa's $\Upsilon_{20}$), for non-CM Shimura-transfer Hilbert motives (Theorem 4), and for non-CM real-quadratic Asai motives without conjugate twists.
  - Proves algebraic independence of $\pi$, both spin periods, and the Petersson squared norm (or any critical standard $L$-value) for genuine full-level scalar even-weight Siegel eigenforms (real algebraic normalization), with sharp effectiveness threshold $3m > 2\kappa - 3$ and exact Wan volume degrees $(80, 86, 92)$ for $\Upsilon_{20}$ at $m = 14, 16, 18$ (and exact Wan degree $2\kappa - 2$ for all 16 spin period matrix entries).
  - Proves that for rational non-CM degree-$d$ Hilbert forms without conjugate twists ($\kappa \ge 4$), $\pi$ with signed periods (or any $\mathbb{F}_2$-affine basis of nonzero critical $L$-values) has transcendence degree $d + 2$, only $m = \kappa - 1$ is effective, and 2-adic Asai Mumford–Tate holds.
  - Establishes higher-rank Siegel period disjointness and the varying mixed Nori period inequality (Theorem 5).

## Lean 4 Formalizations (`lean/` and `lean_tauceti/`)

To the extent permitted by Lean 4 (`v4.35.0`, Mathlib and TauCeti), the paper's core algebraic, Lie-theoretic, Darboux-independence, finite-group, affine-basis, reductive algebraic-group, Hodge, representation-theoretic, semialgebraic, Tannakian, and field-transcendence engines are formalized in two companion packages:

- **`lean/` (`SiegelHilbert118`, pure Mathlib `v4.35.0`):** 34 formal declarations (18 unconditional supporting theorems + 1 simultaneous consistency witness + 15 conditional deductions relative to explicit interface inputs), independently verified with `lake comparator` using `nanoda 0.4.32` on 10 headline declarations. Run `bash scripts/check.sh` inside `lean/`.
- **`lean_tauceti/` (`SiegelHilbert118TauCeti`, Mathlib `v4.35.0` + TauCeti):** 16 companion declarations proved strictly from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and verified by 7 independent export checkers including `nanoda 0.4.32`. Run `bash scripts/check.sh` inside `lean_tauceti/`.

Exact theorem-by-theorem trust boundaries are documented in `CLAIM_MAP.tsv` and `AUDIT_NOTES.md` in each package.

## What is in this repository

- `paper/goel_siegel_hilbert_periods_v1.23.pdf` — frozen PDF of `v1.23` (MD5 `1af62ea438d73e3e5e72d3f0f179e82d`).
- `tex/goel_siegel_hilbert_periods_v1.23.tex` — single-file LaTeX source of `v1.23` (MD5 `5d3875d8d43aad28165520ace8d2e181`, with all 3 TikZ figures inlined).
- `lean/` — pure-Mathlib Lean 4 formalization (`Apache-2.0`, see `lean/LICENSE`).
- `lean_tauceti/` — TauCeti companion Lean 4 formalization (`Apache-2.0`, see `lean_tauceti/LICENSE`).

## Rights & Licenses

- `lean/` and `lean_tauceti/`: Licensed under the Apache License 2.0 (see `lean/LICENSE` and `lean_tauceti/LICENSE`).
- `paper/` and `tex/`: All rights reserved.
