# Audit Notes — SiegelHilbert118TauCeti

*Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).*

## 1. Dependency & Trust Boundary

- **Toolchain:** `leanprover/lean4:v4.35.0` (pinned in `lean-toolchain`).
- **External packages (pinned by git revision in `lakefile.toml` and `lake-manifest.json`, zero machine-local paths):**
  - `mathlib` (`v4.35.0`)
  - `TauCeti` (`https://github.com/TauCetiProject/TauCeti.git`, `rev = "v4.35.0+patch1"`, commit `040e460d13a512f97280ca701265d75f71114490`)
- **Logical dependencies:** Every declaration listed in `CLAIM_MAP.tsv` is audited via `Audit.lean` and `scripts/audit.py` to depend strictly on Lean's standard logical constants `{propext, Classical.choice, Quot.sound}`, with zero custom axioms, zero `sorry`/`admit`, zero `native_decide`, zero `unsafe`/`implemented_by`/`extern`/`csimp`, and zero kernel-bypass options.

## 2. Theorem-by-Theorem Scope & Convention Disclosures

To ensure readers compare the mechanized statements accurately against the paper text, the following scope boundaries and conventions are explicitly recorded:

1. **`P2.1` (`tauceti_sp4_group_scheme_properties`):**
   - Assumes `[CharZero k]` throughout.
   - Smooth geometrically connected normal closed subgroups of $\mathrm{Sp}_4^R \times \mathbb{G}_m$ are represented contravariantly as Hopf-algebra quotients by normal Hopf ideals (`TauCeti.FiniteTypeCommHopfAlgCat.quotient`).
   - The recursive multi-form family `sp4PowerHopf k R` starts at `GL_1` (`R = 0`) and tensors one copy of `Sp_4` per step.
2. **`P2.2` (`tauceti_so4_sl2_pgl2_group_schemes`) vs. `P2.5` (`tauceti_sl2_prod_unique_orthogonal_form`):**
   - `TauCeti.SpecialOrthogonal.coordinateHopfAlgebra k 4` defines $\mathrm{SO}_4$ relative to the standard identity bilinear form, whereas `P2.5` uses the split determinant tensor form `so4BilinForm` on $K^4$. Over $\mathbb{R}$ these two quadratic forms are inequivalent; no field-independent identification between them and no surjectivity claim for $\mathrm{SL}_2 \times \mathrm{SL}_2 \to \mathrm{SO}_4$ is asserted.
   - Both `sl2PowerHopf k R` and `so4PowerHopf k R` start at `GL_1` for `R = 0`.
3. **`P2.3` (`tauceti_hodge_f0_conjugation_and_strictness`):**
   - Formalizes the pure weight-$0$ criterion for conjugation-fixed vectors (`ω.toEquiv x = x → (x ∈ hs.F 0 ↔ x ∈ hs.piece 0)`) and conjugation-stable subspaces (`(∀ x ∈ U, ω.toEquiv x ∈ U) → U ≤ hs.F 0 → U ≤ hs.piece 0`) (`hs.F 0` itself need not be conjugation-invariant), the Tate twist filtration shift `(hs.tateTwist m).F p = hs.F (p + m)`, and Deligne's Mixed Hodge Structure strictness (`LinearMap.range f.toLinearMap ⊓ M₂.F p = (M₁.F p).map f.toLinearMap`) via `TauCeti.Hodge`.
4. **`P2.4` (`tauceti_sp4_unique_symplectic_form`):**
   - Uses Mathlib's `Matrix.J`, whose top-right block is $-I$ (opposite sign to the paper's $+I$). This sign convention does not affect $\mathrm{Sp}_4$-invariance, nondegeneracy, alternation, or uniqueness up to scalars.
5. **`P2.6` (`tauceti_primitive_exterior_square_W`):**
   - Uses Mathlib's `Matrix.J` sign convention for `Matrix.symplecticGroup (Fin 2) K`.
   - `symplecticContraction` sends each of the two distinguished basis wedges (`(inl 0, inr 0)` and `(inl 1, inr 1)`) to $1$ and their sum to $2$.
   - Proves `ext2Matrix (-1) = 1` directly on $\bigwedge^2(K^4)$ without constructing a separate quotient group action of $\mathrm{PGSp}_4$.
6. **`P2.7` (`tauceti_projective_twist_descent`):**
   - Assumes a nontrivial space $V$, the scalar-commutant hypothesis on $\rho_1|_H$ (`∀ T, (∀ h ∈ H, T ∘ ρ₁ h = ρ₁ h ∘ T) → ∃ c : K, T = c • id`), and an explicit linear $H$-intertwining isomorphism $A : V \simeq_K V$ (not merely a projective relation), producing a unique character $\chi : G \to K^\times$ trivial on $H$ for that fixed $A$, without claiming finite order or continuity of $\chi$.
7. **`P2.8` (`tauceti_clifford_index2_self_twist`):**
   - Assumes a character $\eta : G \to K^\times$ equal to $+1$ on $H$ and $-1$ off $H$, together with complementary subspaces $W_1, W_2$ stabilized by $H$ and swapped outside $H$; no properness or index-$2$ claim on $H \le G$ is asserted.
8. **`P2.9` (`tauceti_semialgebraic_wan_volumes`):**
   - Uses `TauCeti.IsSemialgebraic` over $\mathbb{R}$ (arbitrary real polynomial coefficients, not restricted to real algebraic / $k_{\mathbb{R}}$-semialgebraic coefficients) and Lebesgue measure; captures auxiliary real volume realization, padding, products, and disjoint-union additivity only.
9. **`P2.10` (`tauceti_matrix_coeff_right_translation`):**
   - Proves right-translation $G$-equivariance, orbit identification, and injectivity of the matrix-coefficient map for any irreducible representation with a nonzero matrix coefficient.
10. **`P2.11` (`tauceti_alg_indep_scaling_and_tate_shift`) & `P2.12` (`tauceti_fraction_field_no_hth_root`):**
    - `P2.11` preserves given `AlgebraicIndependent K` under nonzero base-field scalings and integer Tate-power shifts.
    - `P2.12` excludes $h$-th roots (for $h \ge 2$ and nonzero base-field scalar $\lambda$) in the formal fraction field `FractionRing (MvPolynomial (Fin 2) K)` and in `IntermediateField.adjoin K {t, q}` for any algebraically independent pair `(t, q)` over $K$; no period-field intersection is claimed.
11. **`P2.13` (`tauceti_general_polynomial_wan_degree`):**
    - Part 1 (`weightedPolyDeg` multiplicativity for nonzero polynomials) is unconditional.
    - Part 2 (exact Wan degree `1 + weightedPolyDeg cost f`) is **conditional** on both the split upper realization bound and the multi-homogeneous translation-test lower bound.
12. **`P2.14` (`tauceti_yoshida_affine_basis_field_indep`):**
    - Parts 1 and 2 (membership in `IntermediateField.adjoin K (Set.range gen)` with $t$ included, and the odd-determinant integer power relation for every $\mathbb{F}_2$-affine basis) are unconditional for nonzero $t, c_\tau^+, c_\tau^-$ (nontrivial signature dimension when $d > 0$).
    - Part 3 (algebraic independence of $(t, u(\varepsilon_0), \dots, u(\varepsilon_d))$ and shifted proportional variants) is **conditional** on `AlgebraicIndependent K gen`.
13. **`P2.15` (`tauceti_tannaka_reconstruction_point`):**
    - Direct application of `TauCeti.Tannaka.Reconstruction` to the coordinate Hopf algebras of $\mathrm{Sp}_4$ and $\mathrm{SO}_4$ over any field $k$.
14. **`P2.16` (`tauceti_intermediate_field_tower_law`):**
    - Given three supplied finite transcendence bases (`b₁ : Fin a → E` of $E / K$, `b₂ : Fin b → F` of $F / E$, and `b₃ : Fin c → F` of $F / K$), Parts 1 and 2 prove that `Sum.elim (fun i => (b₁ i : F)) b₂` is a transcendence basis of $F / K$ and force $a + b = c$.
    - Part 3 (deducing $a = d_C$) is **conditional** on the explicit bounds $a \le d_C$, $b \le d_U - d_C$, $c = d_U$, and $d_C \le d_U$.

## 3. Reproducible Checks

```bash
bash scripts/check.sh
lake env leanchecker SiegelHilbert118TauCeti
```
