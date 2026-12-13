# SiegelHilbert118TauCeti — Lean 4 + TauCeti Companion Formalization

*Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).*

This Lean 4 package (`leanprover/lean4:v4.35.0`, `mathlib v4.35.0`, and `TauCeti v4.35.0+patch1` at commit `040e460d13a512f97280ca701265d75f71114490`) is the **Phase-2 `TauCeti` companion formalization** for *All-Prime Mumford–Tate and Grothendieck's Period Conjecture Hold for Siegel and Hilbert–Asai Motives; Kurokawa's Degree Equals 11 with Sharp $L$-Value Thresholds*. It complements the standalone pure-Mathlib formalization (`SiegelHilbert118`, which carries the 34-declaration baseline and 10-target `lake comparator` + `nanoda` verification) by formalizing 16 additional structural, Hodge-theoretic, representation-theoretic, Tannakian, real-semialgebraic, and field-level transcendence results directly on top of `TauCeti` and Mathlib. See [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) and [`AUDIT_NOTES.md`](AUDIT_NOTES.md) for the exact theorem-by-theorem mapping and unconditional-vs-conditional scope boundary.

## Quick Verification

```bash
bash scripts/check.sh
```

`scripts/check.sh` verifies:
1. `sha256sum -c FROZEN_STATEMENTS_SHA256SUMS` (frozen definitions, statement catalog, and claim map integrity);
2. Zero forbidden constructs (`sorry`, `admit`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `csimp`, custom axioms, or kernel-bypass flags) across all Lean modules;
3. Clean `lake build` of the entire `SiegelHilbert118TauCeti` library;
4. `python3 scripts/audit.py`, confirming every declaration in `CLAIM_MAP.tsv` depends strictly on the three standard Lean logical constants (`propext`, `Classical.choice`, `Quot.sound`).

For an independent kernel replay of the compiled library:

```bash
lake env leanchecker SiegelHilbert118TauCeti
```

## Module Map

| File | Contents |
|---|---|
| `SiegelHilbert118TauCeti/Defs/Basic.lean` | Core definitions: multi-form reductive Hopf algebras (`sp4PowerHopf`, `sl2PowerHopf`, `so4PowerHopf`), split `so4BilinForm` and `sl2ProdRep`, primitive exterior square `primitiveExt2` (`ext2Matrix`, `symplecticContraction`), real semialgebraic volume predicate `HasRealSemialgebraicVolume`, matrix coefficients `matrixCoeff` / `rightRegularRep`, `weightedPolyDeg`, and Yoshida `yoshidaProduct` / `IsF2AffineBasis`. |
| `SiegelHilbert118TauCeti/Paper/Statements.lean` | Single-writer catalog of all 16 public theorems (`P2.1`--`P2.16`), mapped 1-to-1 to `CLAIM_MAP.tsv`. |
| `SiegelHilbert118TauCeti/Proofs/TauCetiGroupHodge.lean` | Proofs of `P2.1`--`P2.3` (`Sp_4`, `SO_4`, `SL_2`, `PGL_2` algebraic group schemes via `TauCeti`, pure weight-0 Hodge conjugation, and Deligne Mixed Hodge Structure strictness). |
| `SiegelHilbert118TauCeti/Proofs/TauCetiRepTheory.lean` | Proofs of `P2.4`--`P2.8` (uniqueness of invariant forms on `Sp_4` and `SL_2 × SL_2`, 5-dimensional primitive exterior square, projective-to-character-twist descent, and sign-character block-swap self-twist). |
| `SiegelHilbert118TauCeti/Proofs/TauCetiSemialgWan.lean` | Proofs of `P2.9`, `P2.10`, `P2.15` (real-coefficient semialgebraic volumes via `TauCeti.IsSemialgebraic`, matrix-coefficient right-translation representation, and Tannakian group-point reconstruction for `Sp_4` and `SO_4`). |
| `SiegelHilbert118TauCeti/Proofs/TauCetiFieldTrdeg.lean` | Proofs of `P2.11`--`P2.14`, `P2.16` (field-level `AlgebraicIndependent` transfer under scaling/Tate shifts, fraction-field & subfield no-$h$-th-root theorem, weighted polynomial degree multiplicativity and conditional Wan degree, Yoshida $\mathbb{F}_2$-affine basis power relation and conditional independence transfer, and `IntermediateField` transcendence-basis tower law and conditional squeeze). |
| `Audit.lean` & `scripts/audit.py` | Automated `#print axioms` check for all 16 mapped declarations. |

## Scope & Precision Notes

Every statement in `SiegelHilbert118TauCeti/Paper/Statements.lean` is proved with zero custom axioms and strictly standard Lean logical constants, with the following explicit scope boundaries (see `AUDIT_NOTES.md` for full details):

- **Algebraic group schemes (`P2.1`--`P2.2`) vs. split Kronecker form (`P2.5`):** `P2.1` assumes `[CharZero k]`, represents smooth geometrically connected normal closed subgroups contravariantly via Hopf quotients, and starts each power family at `GL_1` for `R = 0`. `TauCeti.SpecialOrthogonal.coordinateHopfAlgebra k 4` in `P2.2` uses the standard identity bilinear form, whereas `P2.5` uses the split determinant tensor form `so4BilinForm` on $K^4$ (inequivalent over $\mathbb{R}$); no field-independent identification between the two forms and no surjectivity of $\mathrm{SL}_2 \times \mathrm{SL}_2 \to \mathrm{SO}_4$ is claimed.
- **Matrix sign and exterior-square conventions (`P2.4`, `P2.6`):** Mathlib's `Matrix.J` has top-right block $-I$ (opposite sign to the paper's $+I$; harmless for invariance, nondegeneracy, and kernel). `P2.6` proves `ext2Matrix (-1) = 1` directly without constructing a quotient group action; `symplecticContraction` sends each of the two distinguished basis wedges to $1$ and their sum to $2$.
- **Twist hypotheses (`P2.7`, `P2.8`):** `P2.7` assumes a nontrivial space $V$, a scalar-commutant hypothesis on $\rho_1|_H$, and a linear $H$-intertwiner $A$ (not merely a projective relation), giving uniqueness of $\chi$ for that fixed $A$ without finite-order or continuity claims. `P2.8` assumes a sign character $\eta$ and complementary subspaces swapped outside $H$ without asserting properness or index $2$.
- **Real semialgebraic volumes (`P2.9`):** Uses `TauCeti.IsSemialgebraic` over $\mathbb{R}$ (arbitrary real polynomial coefficients, rather than restricting to $k_{\mathbb{R}}$-semialgebraic Wan realizations), proving auxiliary real volume properties only.
- **Conditional final clauses (`P2.13`, `P2.14`, `P2.16`):** While the core algebraic identities and tower laws are unconditional, the exact Wan-degree equality in `P2.13` is conditional on both split upper/lower bounds, the independence transfer in `P2.14` is conditional on generator independence `AlgebraicIndependent K gen` (nontrivial signature dimension for $d > 0$, with $t$ included in the adjoined field), and the final dimension squeeze in `P2.16` is conditional on the four explicit dimension bounds.
- **What remains in the paper (arithmetic/analytic inputs):** The deep automorphic, Galois-representation, motivic Galois / Grothendieck period conjecture, and analytic/transcendence inputs of the paper are not formalized in this companion library.
