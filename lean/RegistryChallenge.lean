/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import SiegelHilbert118.Defs.Basic
public import SiegelHilbert118.Defs.Hypotheses
public import Mathlib.Algebra.Field.ZMod

/-! # Comparison Challenge for *Siegel $\mathrm{GSp}_4$ and Hilbert Automorphic Motives*

Statement-only Comparator challenge containing ten genuinely substantive, non-tautological
declarations:
1. `sp4_finrank` (pure Mathlib: $\dim_K \mathfrak{sp}_4 = 10$ and $\dim_K \mathfrak{gsp}_4 = 11$);
2. `centralizer_double_transposition_d8` (pure Mathlib: $C_{S_4}((01)(23)) \simeq D_8$ and index-$2$ block stabilizer);
3. `sym3_phi_embedding_rigidity` (pure Mathlib: $\Phi = \operatorname{Sym}^3 \otimes \det^{-1}$ embedding & rigidity);
4. `prop_4_2_complementary_minor` (pure Mathlib: exact complementary-minor identity $\det(a,A_2)\det(c,D_2) - \det(a,B_2)\det(c,C_2) = \mu q$);
5. `darboux_monomials_algebraicIndependent` (pure Mathlib: Darboux specialization & `AlgebraicIndependent` of $3r+1$ monomials);
6. `quadric_irreducible_and_no_hth_root` (pure Mathlib: quadric irreducibility, substitution injectivity & UFD no-$h$-th-root);
7. `thm_3_std_L_effectiveness` (full degree-$5$ standard $L$-value effectiveness threshold & Kurokawa $\Upsilon_{20}$ degrees `80, 86, 92` from split Lemma 5.1/5.2 bounds);
8. `spin4_to_so4_exact_kernel_and_dim` (pure Mathlib: $\mathrm{Spin}_4 \to \mathrm{SO}_4$ exact kernel, $\dim \mathfrak{so}_4 = 6$, parity sign & Asai subset-sum extrema);
9. `affine_basis_matrix_det_odd` (pure Mathlib: $\mathbb{F}_2$-affine basis odd-determinant & finite-index lattice theorem);
10. `thm_4_hilbert_L_effectiveness` (Hilbert critical $L$-value effectiveness threshold & all-degree Asai MT dimension from split Lemma 5.1/5.2 bounds). -/

@[expose] public section
noncomputable section

namespace SiegelHilbert118

open Matrix Finset

theorem sp4_finrank
    (K : Type*) [Field K] (hchar : (2 : K) ≠ 0) :
    Module.finrank K (sp4LieSubmodule K) = 10 ∧
    Module.finrank K (gsp4LieSubmodule K) = 11 := by
  sorry

theorem centralizer_double_transposition_d8 :
    doubleTransposition ^ 2 = 1 ∧
    (∀ x : Fin 4, doubleTransposition x ≠ x) ∧
    Nat.card centralizerDoubleTransp = 8 ∧
    Nonempty (centralizerDoubleTransp ≃* DihedralGroup 4) ∧
    (∀ σ ∈ centralizerDoubleTransp, PreservesTwoBlockPartition σ) ∧
    (∀ Γ : Subgroup (Equiv.Perm (Fin 4)),
      Γ ≤ centralizerDoubleTransp →
      (∀ x y : Fin 4, ∃ g ∈ Γ, g x = y) →
      ∃ H : Subgroup Γ, H.index = 2 ∧ ∀ g ∈ H, block01.image (g : Equiv.Perm (Fin 4)) = block01) := by
  sorry

theorem sym3_phi_embedding_rigidity
    (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    sym3Phi (1 : Matrix (Fin 2) (Fin 2) K) = 1 ∧
    (∀ A B : Matrix (Fin 2) (Fin 2) K, A.det ≠ 0 → B.det ≠ 0 →
      sym3Phi (A * B) = sym3Phi A * sym3Phi B) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) K, A.det ≠ 0 →
      (sym3Phi A).transpose * sym3J K * sym3Phi A = A.det • sym3J K) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) K, A.det ≠ 0 → sym3Phi A = 1 → A = 1) ∧
    (∀ wt : SiegelWeight,
      (wt.k₂ - 2) - 0 = (wt.k₁ - 1) - (wt.k₂ - 2) → wt.k₁ = 2 * wt.k₂ - 3) ∧
    (∀ κ : ℕ, 4 ≤ κ → κ ≠ 2 * κ - 3) := by
  sorry

theorem prop_4_2_complementary_minor
    {R : Type*} [CommRing R] (μ : R) (P : Matrix (Fin 4) (Fin 4) R)
    (hP : P * symplecticJ R * P.transpose = μ • symplecticJ R) :
    (P 0 0 * P 1 1 - P 1 0 * P 0 1) * (P 2 0 * P 3 3 - P 3 0 * P 2 3) -
    (P 0 0 * P 1 3 - P 1 0 * P 0 3) * (P 2 0 * P 3 1 - P 3 0 * P 2 1) =
    μ * peterssonQuadric P := by
  sorry

theorem darboux_monomials_algebraicIndependent
    (K : Type*) [Field K] (r : ℕ) :
    (∀ (s x y z h : K) (w : ℕ), x ≠ 0 → y ≠ 0 →
      IsGSp4 (darbouxSpecMatrix s x y z h w) (s ^ w) ∧
      (darbouxSpecMatrix s x y z h w).det = s ^ (2 * w) ∧
      (s ≠ 0 → (darbouxSpecMatrix s x y z h w).det ≠ 0) ∧
      (blockA (darbouxSpecMatrix s x y z h w)).det = x * y ∧
      (blockC (darbouxSpecMatrix s x y z h w)).det = z * h ∧
      peterssonQuadric (darbouxSpecMatrix s x y z h w) = x * z) ∧
    AlgebraicIndependent K
      (fun idx : Option (Fin r × Fin 3) =>
        match idx with
        | none => (MvPolynomial.X (none : Option (Fin r × Fin 4)) :
            MvPolynomial (Option (Fin r × Fin 4)) K)
        | some (i, 0) =>
            MvPolynomial.X (some (i, 0)) * MvPolynomial.X (some (i, 1))
        | some (i, 1) =>
            MvPolynomial.X (some (i, 2)) * MvPolynomial.X (some (i, 3))
        | some (i, 2) =>
            MvPolynomial.X (some (i, 0)) * MvPolynomial.X (some (i, 2))) := by
  sorry

theorem quadric_irreducible_and_no_hth_root
    (K : Type*) [Field K] :
    Irreducible (MvPolynomial.X (0 : Fin 4) * MvPolynomial.X 2 +
                 MvPolynomial.X 1 * MvPolynomial.X 3 : MvPolynomial (Fin 4) K) ∧
    Function.Injective
      (MvPolynomial.aeval (R := K)
        (fun i : Fin 2 =>
          match i with
          | 0 => (MvPolynomial.X (0 : Fin 5) : MvPolynomial (Fin 5) K)
          | 1 => MvPolynomial.X 1 * MvPolynomial.X 3 + MvPolynomial.X 2 * MvPolynomial.X 4)) ∧
    (∀ (h : ℕ), 2 ≤ h →
      ∀ (lam : K), lam ≠ 0 →
      ∀ (b : ℤ) (P Q : MvPolynomial (Fin 2) K), Q ≠ 0 →
        let tPoly : MvPolynomial (Fin 2) K := MvPolynomial.X 0
        let qPoly : MvPolynomial (Fin 2) K := MvPolynomial.X 1
        ¬ (if 0 ≤ b then
            P ^ h = MvPolynomial.C lam * tPoly ^ b.toNat * qPoly * Q ^ h
           else
            P ^ h * tPoly ^ (-b).toNat = MvPolynomial.C lam * qPoly * Q ^ h)) := by
  sorry

theorem thm_3_std_L_effectiveness
    {C : Type*} [Field C] {k : Subfield C}
    (inp : SiegelStdLInput C k)
    (W : WanBoundsModel C k inp.t (peterssonQuadric inp.P) (2 * inp.κ - 3)) :
    let w : ℕ := 2 * inp.κ - 3
    (∀ m : ℕ, Even m → 3 * m ≠ w) ∧
    (∀ m : ℕ, IsCriticalStdPos inp.κ (m : ℤ) →
      W.isExtended (inp.L_std (m : ℤ)) ∧
      W.isExtended (inp.L_std_tw m) ∧
      (3 * m < w →
        ¬ W.isEffective (inp.L_std (m : ℤ)) ∧ W.wanDeg (inp.L_std (m : ℤ)) = ⊤ ∧
        ¬ W.isEffective (inp.L_std_tw m) ∧ W.wanDeg (inp.L_std_tw m) = ⊤) ∧
      (w < 3 * m →
        W.isEffective (inp.L_std (m : ℤ)) ∧
        W.wanDeg (inp.L_std (m : ℤ)) = ((wanDegreeStd inp.κ m : ℕ) : WithTop ℕ) ∧
        W.isEffective (inp.L_std_tw m) ∧
        W.wanDeg (inp.L_std_tw m) = ((wanDegreeStd inp.κ m : ℕ) : WithTop ℕ)) ∧
      W.isExtended (inp.L_std (1 - (m : ℤ))) ∧
      ¬ W.isEffective (inp.L_std (1 - (m : ℤ)))) ∧
    (W.isExtended inp.I_norm ∧ ¬ W.isEffective inp.I_norm) ∧
    (W.isExtended inp.N_norm ∧ ¬ W.isEffective inp.N_norm) ∧
    (W.isExtended inp.cPlusW ∧ ¬ W.isEffective inp.cPlusW) ∧
    (W.isExtended inp.cMinusW ∧ ¬ W.isEffective inp.cMinusW) ∧
    (W.isEffective (peterssonQuadric inp.P) ∧
      W.wanDeg (peterssonQuadric inp.P) = ((4 * inp.κ - 5 : ℕ) : WithTop ℕ)) ∧
    (inp.κ = 20 →
      (∀ m ∈ ({2, 4, 6, 8, 10, 12} : Finset ℕ), ¬ W.isEffective (inp.L_std (m : ℤ))) ∧
      (W.isEffective (inp.L_std 14) ∧ W.wanDeg (inp.L_std 14) = (80 : WithTop ℕ)) ∧
      (W.isEffective (inp.L_std 16) ∧ W.wanDeg (inp.L_std 16) = (86 : WithTop ℕ)) ∧
      (W.isEffective (inp.L_std 18) ∧ W.wanDeg (inp.L_std 18) = (92 : WithTop ℕ))) := by
  sorry

theorem spin4_to_so4_exact_kernel_and_dim
    (K : Type*) [Field K] (hchar : (2 : K) ≠ 0)
    {d : ℕ} (wt : HilbertWeight d) :
    (∀ A₁ A₂ B₁ B₂ : Matrix (Fin 2) (Fin 2) K,
      kronecker2x2 (A₁ * A₂) (B₁ * B₂) = kronecker2x2 A₁ B₁ * kronecker2x2 A₂ B₂) ∧
    (∀ A B : Matrix (Fin 2) (Fin 2) K,
      (kronecker2x2 A B).transpose * so4FormS K * kronecker2x2 A B = (A.det * B.det) • so4FormS K) ∧
    (∀ A B : Matrix (Fin 2) (Fin 2) K, A.det = 1 → B.det = 1 →
      (kronecker2x2 A B = 1 ↔ (A = 1 ∧ B = 1) ∨ (A = -1 ∧ B = -1))) ∧
    Module.finrank K (so4LieSubmodule K) = 6 ∧
    (∀ k₁ k₂ : ℕ, 2 ≤ k₁ → 2 ≤ k₂ → k₁ % 2 = k₂ % 2 →
      ((-1 : ℤ) ^ 2) * ((-1 : ℤ) ^ (k₁ - 2)) * ((-1 : ℤ) ^ (k₂ - 2)) = 1) ∧
    (∀ S : Finset (Fin d),
      wt.asaiSubsetHT S ≤ wt.W_As ∧
      (wt.asaiSubsetHT S = 0 ↔ S = ∅) ∧
      (wt.asaiSubsetHT S = wt.W_As ↔ S = Finset.univ)) := by
  sorry

theorem affine_basis_matrix_det_odd
    {d : ℕ} (ε : Fin (d + 1) → (Fin d → ZMod 2))
    (hε : IsF2AffineBasis ε) :
    (∀ δ : Fin d → ZMod 2, IsF2AffineBasis (fun j => δ + ε j)) ∧
    ((affineExponentMatrix ε).det : ZMod 2) = 1 ∧
    (affineExponentMatrix ε).det ≠ 0 ∧
    (∀ v : Fin (d + 1) → ℤ,
      ∃ coeffs : Fin (d + 1) → ℤ,
        ∀ col : Fin (d + 1),
          (affineExponentMatrix ε).det * v col =
            ∑ row : Fin (d + 1), coeffs row * affineExponentMatrix ε row col) := by
  sorry

theorem thm_4_hilbert_L_effectiveness
    {d : ℕ} {C : Type*} [Field C] {k : Subfield C}
    (sh : SignedShimuraInput d C k)
    (asai : HilbertAsaiInput d)
    (hR_d : asai.R_hilb = d) :
    (∀ (ε : Fin d → ZMod 2) (m : ℕ), 1 ≤ m → m ≤ sh.κ - 1 → sh.L_hilb ε m ≠ 0 →
      AlgProportional k (sh.L_hilb ε m)
        (sh.t ^ ((d : ℤ) * ((m : ℤ) - (sh.κ : ℤ) + 1)) * sh.alpha (sh.delta + ε)) ∧
      (m ≤ sh.κ - 2 → ¬ sh.isEffective (sh.L_hilb ε m))) ∧
    (∀ ε : Fin d → ZMod 2,
      sh.L_hilb ε (sh.κ - 1) ≠ 0 ∧
      sh.isEffective (sh.L_hilb ε (sh.κ - 1)) ∧
      sh.wanDeg (sh.L_hilb ε (sh.κ - 1)) = ((1 + d * (sh.κ - 1) : ℕ) : WithTop ℕ)) ∧
    (∀ ℓ : ℕ, Nat.Prime ℓ → asai.monodromyDim ℓ = 1 + 3 * d) ∧
    asai.mtDim = 1 + 3 * d := by
  sorry

end SiegelHilbert118
end
end
