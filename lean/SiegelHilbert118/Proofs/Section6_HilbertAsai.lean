/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import SiegelHilbert118.Defs.Basic
public import SiegelHilbert118.Defs.Hypotheses
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases

/-! # Section 6 Proofs: Hilbert Modular Forms, Yoshida's Period Conjecture, and All-Degree Asai Motives

Pure Mathlib proofs and split-bound deductions for Section 6 of
*Siegel $\mathrm{GSp}_4$ and Hilbert Automorphic Motives*:
1. `sl2_finrank_and_hilbert_ht_proved`: $\dim_K \mathfrak{sl}_2(K) = 3$ and strict Hilbert
   Hodge--Tate weight separation across arbitrary (parallel or non-parallel) weights;
2. `prop_6_1_lem_6_2_thm_6_3_hilbert_monodromy_proved` and `thm_6_4_cor_6_5_hilbert_mt_gpc_proved`;
3. `spin4_to_so4_exact_kernel_and_dim_proved` and `thm_6_6_asai_real_quadratic_proved`:
   exact Kronecker kernel $\{(I_2, I_2), (-I_2, -I_2)\}$, $\dim_K \mathfrak{so}_4(K, S) = 6$,
   Poincaré parity $+1$, and Asai subset-sum extrema;
4. `affine_basis_matrix_det_odd_proved`: $\mathbb{F}_2$-affine basis translation invariance,
   odd integer determinant, and adjugate finite-index sublattice;
5. `segre_flattening_and_partial_conj_basis_proved`: vanishing of all $2 \times 2$ tensor
   flattening minors on pure tensors, partial-conjugation commutation, $2 \times 2$ basis
   determinant $-2 c_+ c_- \neq 0$, and Hodge weight sum identity;
6. `thm_4_hilbert_L_effectiveness_proved`: Hilbert critical $L$-value proportionality,
   effectiveness threshold at $m = \kappa - 1$, exact Wan volume degree $1 + d(\kappa - 1)$,
   and all-degree Asai monodromy / Mumford--Tate dimension $1 + 3d$. -/

@[expose] public section
noncomputable section

namespace SiegelHilbert118

open Matrix Finset

/-! ### Helper Lemmas -/

/-- Explicit $K$-linear equivalence $K^3 \simeq_K \mathfrak{sl}_2(K)$. -/
private def sl2ToMat {K : Type*} [Field K] (v : Fin 3 → K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j => match i, j with
    | 0, 0 => v 0 | 0, 1 => v 1
    | 1, 0 => v 2 | 1, 1 => -v 0

private def sl2FromMat {K : Type*} [Field K] (X : Matrix (Fin 2) (Fin 2) K) : Fin 3 → K :=
  fun k => match k with
    | 0 => X 0 0 | 1 => X 0 1 | 2 => X 1 0

private theorem sl2ToMat_mem {K : Type*} [Field K] (v : Fin 3 → K) :
    sl2ToMat v ∈ sl2LieSubmodule K := by
  change Matrix.trace (sl2ToMat v) = 0
  simp [Matrix.trace_fin_two, sl2ToMat]

private def sl2LinearEquiv (K : Type*) [Field K] :
    (Fin 3 → K) ≃ₗ[K] sl2LieSubmodule K where
  toFun v := ⟨sl2ToMat v, sl2ToMat_mem v⟩
  map_add' u v := by
    apply Subtype.ext
    ext i j
    rw [Submodule.coe_add, Matrix.add_apply]
    fin_cases i <;> fin_cases j <;> dsimp [sl2ToMat, Pi.add_apply]
    all_goals ring
  map_smul' c v := by
    apply Subtype.ext
    ext i j
    rw [SetLike.val_smul, RingHom.id_apply, Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;> dsimp [sl2ToMat, Pi.smul_apply, smul_eq_mul]
    all_goals ring
  invFun X := sl2FromMat X.1
  left_inv v := by
    ext i
    fin_cases i <;> rfl
  right_inv X := by
    apply Subtype.ext
    ext i j
    have htr : X.1 0 0 + X.1 1 1 = 0 := by
      simpa [sl2LieSubmodule, Matrix.trace_fin_two] using X.2
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · rfl
    · exact (eq_neg_of_add_eq_zero_right htr).symm

/-- Standalone $\dim_K \mathfrak{sl}_2(K) = 3$ over any field $K$. -/
theorem sl2_finrank_eq (K : Type*) [Field K] :
    Module.finrank K (sl2LieSubmodule K) = 3 := by
  rw [← (sl2LinearEquiv K).finrank_eq, Module.finrank_fin_fun]

private def so4ToMat {K : Type*} [Field K] (v : Fin 6 → K) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j => match i, j with
    | 0, 0 => -v 2 | 0, 1 => -v 4 | 0, 2 => -v 5 | 0, 3 => 0
    | 1, 0 =>  v 1 | 1, 1 =>  v 3 | 1, 2 =>    0 | 1, 3 => -v 5
    | 2, 0 =>  v 0 | 2, 1 =>    0 | 2, 2 => -v 3 | 2, 3 => -v 4
    | 3, 0 =>    0 | 3, 1 =>  v 0 | 3, 2 =>  v 1 | 3, 3 =>  v 2

private def so4FromMat {K : Type*} [Field K] (X : Matrix (Fin 4) (Fin 4) K) : Fin 6 → K :=
  fun k => match k with
    | 0 => X 3 1 | 1 => X 3 2 | 2 => X 3 3 | 3 => X 1 1 | 4 => -X 2 3 | 5 => -X 1 3

private theorem so4FormS_mul {K : Type*} [Field K] (X : Matrix (Fin 4) (Fin 4) K) (i j : Fin 4) :
    (so4FormS K * X) i j =
      match i with
      | 0 => X 3 j
      | 1 => -X 2 j
      | 2 => -X 1 j
      | 3 => X 0 j := by
  fin_cases i <;> simp [so4FormS, Matrix.mul_apply, Fin.sum_univ_four]

private theorem transpose_mul_so4FormS {K : Type*} [Field K] (X : Matrix (Fin 4) (Fin 4) K)
    (i j : Fin 4) :
    (X.transpose * so4FormS K) i j =
      match j with
      | 0 => X 3 i
      | 1 => -X 2 i
      | 2 => -X 1 i
      | 3 => X 0 i := by
  fin_cases j <;> simp [so4FormS, Matrix.mul_apply, Fin.sum_univ_four]

private theorem so4ToMat_mem {K : Type*} [Field K] (v : Fin 6 → K) :
    so4ToMat v ∈ so4LieSubmodule K := by
  change (so4ToMat v).transpose * so4FormS K + so4FormS K * so4ToMat v = 0
  ext i j
  rw [Matrix.add_apply, transpose_mul_so4FormS, so4FormS_mul, Matrix.zero_apply]
  fin_cases i <;> fin_cases j <;> (dsimp [so4ToMat]; ring)

/-- Explicit $K$-linear equivalence $K^6 \simeq_K \mathfrak{so}_4(K, S)$ for $\operatorname{char} K \neq 2$. -/
private def so4LinearEquiv (K : Type*) [Field K] (hchar : (2 : K) ≠ 0) :
    (Fin 6 → K) ≃ₗ[K] so4LieSubmodule K where
  toFun v := ⟨so4ToMat v, so4ToMat_mem v⟩
  map_add' u v := by
    apply Subtype.ext
    ext i j
    rw [Submodule.coe_add, Matrix.add_apply]
    fin_cases i <;> fin_cases j <;> dsimp [so4ToMat, Pi.add_apply]
    all_goals ring
  map_smul' c v := by
    apply Subtype.ext
    ext i j
    rw [SetLike.val_smul, RingHom.id_apply, Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;> dsimp [so4ToMat, Pi.smul_apply, smul_eq_mul]
    all_goals ring
  invFun X := so4FromMat X.1
  left_inv v := by
    ext i
    fin_cases i <;> simp [so4FromMat, so4ToMat]
  right_inv X := by
    have hX : X.1.transpose * so4FormS K + so4FormS K * X.1 = 0 := X.2
    have hent : ∀ i j : Fin 4,
        (X.1.transpose * so4FormS K) i j + (so4FormS K * X.1) i j = 0 := fun i j => by
      simpa only [Matrix.add_apply, Matrix.zero_apply] using congrFun (congrFun hX i) j
    have h2zero : ∀ a : K, a + a = 0 → a = 0 := by
      intro a ha
      have h2a : (2 : K) * a = 0 := by rw [two_mul]; exact ha
      exact (mul_eq_zero.mp h2a).resolve_left hchar
    have h00 : X.1 3 0 + X.1 3 0 = 0 := by simpa [transpose_mul_so4FormS, so4FormS_mul] using hent 0 0
    have h01 : -X.1 2 0 + X.1 3 1 = 0 := by simpa [transpose_mul_so4FormS, so4FormS_mul] using hent 0 1
    have h02 : -X.1 1 0 + X.1 3 2 = 0 := by simpa [transpose_mul_so4FormS, so4FormS_mul] using hent 0 2
    have h03 : X.1 0 0 + X.1 3 3 = 0 := by simpa [transpose_mul_so4FormS, so4FormS_mul] using hent 0 3
    have h11 : -X.1 2 1 + -X.1 2 1 = 0 := by simpa [transpose_mul_so4FormS, so4FormS_mul] using hent 1 1
    have h12 : -X.1 1 1 + -X.1 2 2 = 0 := by simpa [transpose_mul_so4FormS, so4FormS_mul] using hent 1 2
    have h13 : X.1 0 1 + -X.1 2 3 = 0 := by simpa [transpose_mul_so4FormS, so4FormS_mul] using hent 1 3
    have h22 : -X.1 1 2 + -X.1 1 2 = 0 := by simpa [transpose_mul_so4FormS, so4FormS_mul] using hent 2 2
    have h23 : X.1 0 2 + -X.1 1 3 = 0 := by simpa [transpose_mul_so4FormS, so4FormS_mul] using hent 2 3
    have h33 : X.1 0 3 + X.1 0 3 = 0 := by simpa [transpose_mul_so4FormS, so4FormS_mul] using hent 3 3
    have hz30 : X.1 3 0 = 0 := h2zero _ h00
    have hz03 : X.1 0 3 = 0 := h2zero _ h33
    have hz21 : X.1 2 1 = 0 := by
      apply h2zero
      linear_combination -h11
    have hz12 : X.1 1 2 = 0 := by
      apply h2zero
      linear_combination -h22
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [so4ToMat, so4FromMat, Matrix.of_apply, neg_neg]
    · exact (by linear_combination -h03 : -X.1 3 3 = X.1 0 0)
    · exact (by linear_combination -h13 : X.1 2 3 = X.1 0 1)
    · exact (by linear_combination -h23 : X.1 1 3 = X.1 0 2)
    · exact hz03.symm
    · exact (by linear_combination h02 : X.1 3 2 = X.1 1 0)
    · rfl
    · exact hz12.symm
    · rfl
    · exact (by linear_combination h01 : X.1 3 1 = X.1 2 0)
    · exact hz21.symm
    · exact (by linear_combination h12 : -X.1 1 1 = X.1 2 2)
    · rfl
    · exact hz30.symm
    · rfl
    · rfl
    · rfl

/-- Standalone $\dim_K \mathfrak{so}_4(K, S) = 6$ over any field $K$ with $\operatorname{char} K \neq 2$. -/
theorem so4_finrank_eq (K : Type*) [Field K] (hchar : (2 : K) ≠ 0) :
    Module.finrank K (so4LieSubmodule K) = 6 := by
  rw [← (so4LinearEquiv K hchar).finrank_eq, Module.finrank_fin_fun]

/-- Helper computing `mtDim` from `HilbertAsaiInput` via `ReductiveIdealSystem` and `sl2_finrank_eq`. -/
private theorem hilbert_mtDim_eq {d : ℕ} (inp : HilbertAsaiInput d) :
    inp.mtDim = 1 + 3 * inp.R_hilb := by
  have hideals : inp.f0Sys.mtIdeals = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr inp.f0Sys.hodge_nontrivial_ideal
  have htorus : inp.f0Sys.mtTorusDim = 1 :=
    le_antisymm inp.f0Sys.hTorus_le inp.f0Sys.hodge_nontrivial_torus
  rw [inp.h_mt_eq_f0, hideals, htorus]
  have hsum : ∑ j : Fin inp.R_hilb, inp.f0Sys.idealDim j = 3 * inp.R_hilb := by
    simp_rw [inp.h_ideal_dims, sl2_finrank_eq ℚ]
    simp [mul_comm]
  rw [hsum]

private theorem algProportional_symm {C : Type*} [Field C] {k : Subfield C} {u v : C}
    (h : AlgProportional k u v) : AlgProportional k v u := by
  rcases h with ⟨hu, hv, huv⟩
  refine ⟨hv, hu, ?_⟩
  have hinv : (u / v)⁻¹ = v / u := inv_div u v
  rw [← hinv]
  exact k.inv_mem huv

private theorem algProportional_trans {C : Type*} [Field C] {k : Subfield C} {u v w : C}
    (h₁ : AlgProportional k u v) (h₂ : AlgProportional k v w) : AlgProportional k u w := by
  rcases h₁ with ⟨hu, hv, huv⟩
  rcases h₂ with ⟨_, hw, hvw⟩
  refine ⟨hu, hw, ?_⟩
  have hmul : u / w = (u / v) * (v / w) := by field_simp
  rw [hmul]
  exact k.mul_mem huv hvw

private theorem algProportional_mul_left {C : Type*} [Field C] {k : Subfield C} {c u v : C}
    (hc : c ≠ 0) (h : AlgProportional k u v) : AlgProportional k (c * u) (c * v) := by
  rcases h with ⟨hu, hv, huv⟩
  refine ⟨mul_ne_zero hc hu, mul_ne_zero hc hv, ?_⟩
  rw [mul_div_mul_left u v hc]
  exact huv

/-! ### Proved Section 6 Theorems -/

/-- Proved counterpart of `sl2_finrank_and_hilbert_ht`. -/
theorem sl2_finrank_and_hilbert_ht_proved
    (K : Type*) [Field K] {d : ℕ} (wt : HilbertWeight d) :
    Module.finrank K (sl2LieSubmodule K) = 3 ∧
    (∀ τ : Fin d,
      Even (wt.k₀ - wt.k τ) ∧
      Even (wt.k₀ + wt.k τ - 2) ∧
      2 * wt.htLow τ < wt.w ∧
      wt.w < 2 * wt.htHigh τ ∧
      wt.htLow τ < wt.htHigh τ) := by
  refine ⟨sl2_finrank_eq K, ?_⟩
  intro τ
  have hd_pos : 0 < d := by have := wt.hd; omega
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
  obtain ⟨τ₀, -, hτ₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne wt.k
  have hk₀_eq : wt.k₀ = wt.k τ₀ := hτ₀
  have hle : wt.k τ ≤ wt.k₀ := Finset.le_sup (Finset.mem_univ τ)
  have hge : 2 ≤ wt.k τ := wt.hk_ge τ
  have hpar : wt.k₀ % 2 = wt.k τ % 2 := by
    rw [hk₀_eq]
    exact wt.hk_par τ₀ τ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.even_iff.mpr (by omega)
  · exact Nat.even_iff.mpr (by omega)
  · unfold HilbertWeight.htLow HilbertWeight.w
    omega
  · unfold HilbertWeight.htHigh HilbertWeight.w
    omega
  · unfold HilbertWeight.htLow HilbertWeight.htHigh
    omega

/-- Proved counterpart of `prop_6_1_lem_6_2_thm_6_3_hilbert_monodromy`. -/
theorem prop_6_1_lem_6_2_thm_6_3_hilbert_monodromy_proved
    {d : ℕ} (inp : HilbertAsaiInput d) :
    ∀ ℓ : ℕ, Nat.Prime ℓ → inp.monodromyDim ℓ = 1 + 3 * inp.R_hilb := by
  intro ℓ hℓ
  rw [inp.h_monodromy ℓ hℓ, sl2_finrank_eq ℚ]
  ring

/-- Proved counterpart of `thm_6_4_cor_6_5_hilbert_mt_gpc`. -/
theorem thm_6_4_cor_6_5_hilbert_mt_gpc_proved
    {d : ℕ} (inp : HilbertAsaiInput d)
    (h_upper : inp.noriDim ≤ 1 + 3 * inp.R_hilb) :
    1 + 3 * inp.R_hilb ≤ inp.trdeg ∧
    inp.trdeg = 1 + 3 * inp.R_hilb ∧
    inp.noriDim = 1 + 3 * inp.R_hilb ∧
    inp.mtDim = 1 + 3 * inp.R_hilb ∧
    (inp.R_hilb = d → inp.trdeg = 1 + 3 * d) := by
  have hm2 : inp.monodromyDim 2 = 1 + 3 * inp.R_hilb :=
    prop_6_1_lem_6_2_thm_6_3_hilbert_monodromy_proved inp 2 Nat.prime_two
  have hlow : 1 + 3 * inp.R_hilb ≤ inp.trdeg := by
    have := inp.h_oaim_lower
    omega
  have htr : inp.trdeg = 1 + 3 * inp.R_hilb := by
    have := inp.h_trdeg_le_nori
    omega
  have hnori : inp.noriDim = 1 + 3 * inp.R_hilb := by
    have := inp.h_trdeg_le_nori
    omega
  have hmt : inp.mtDim = 1 + 3 * inp.R_hilb := hilbert_mtDim_eq inp
  refine ⟨hlow, htr, hnori, hmt, fun hRd => by rw [htr, hRd]⟩

/-- Proved counterpart of `spin4_to_so4_exact_kernel_and_dim`. -/
theorem spin4_to_so4_exact_kernel_and_dim_proved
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
  refine ⟨?_, ?_, ?_, so4_finrank_eq K hchar, ?_, ?_⟩
  · intro A₁ A₂ B₁ B₂
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [kronecker2x2, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four] <;> ring
  · intro A B
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [kronecker2x2, so4FormS, Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_four] <;> ring
  · intro A B hA hB
    constructor
    · intro hK
      have hent : ∀ i j : Fin 4, kronecker2x2 A B i j = (1 : Matrix (Fin 4) (Fin 4) K) i j :=
        fun i j => congrFun (congrFun hK i) j
      have h00 : A 0 0 * B 0 0 = 1 := by simpa [kronecker2x2] using hent 0 0
      have h01 : A 0 0 * B 0 1 = 0 := by simpa [kronecker2x2] using hent 0 1
      have h10 : A 0 0 * B 1 0 = 0 := by simpa [kronecker2x2] using hent 1 0
      have h11 : A 0 0 * B 1 1 = 1 := by simpa [kronecker2x2] using hent 1 1
      have h02 : A 0 1 * B 0 0 = 0 := by simpa [kronecker2x2] using hent 0 2
      have h20 : A 1 0 * B 0 0 = 0 := by simpa [kronecker2x2] using hent 2 0
      have h22 : A 1 1 * B 0 0 = 1 := by simpa [kronecker2x2] using hent 2 2
      have hA00 : A 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one h00
      have hB00 : B 0 0 ≠ 0 := right_ne_zero_of_mul_eq_one h00
      have hB01 : B 0 1 = 0 := (mul_eq_zero.mp h01).resolve_left hA00
      have hB10 : B 1 0 = 0 := (mul_eq_zero.mp h10).resolve_left hA00
      have hA01 : A 0 1 = 0 := (mul_eq_zero.mp h02).resolve_right hB00
      have hA10 : A 1 0 = 0 := (mul_eq_zero.mp h20).resolve_right hB00
      have hB11 : B 1 1 = B 0 0 := mul_left_cancel₀ hA00 (h11.trans h00.symm)
      have hA11 : A 1 1 = A 0 0 := mul_right_cancel₀ hB00 (h22.trans h00.symm)
      have hdetA : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
        simpa [Matrix.det_fin_two] using hA
      have hAsq : (A 0 0 - 1) * (A 0 0 + 1) = 0 := by
        rw [hA11, hA01, hA10] at hdetA
        linear_combination hdetA
      rcases mul_eq_zero.mp hAsq with hA1 | hAm1
      · have ha : A 0 0 = 1 := sub_eq_zero.mp hA1
        have hb : B 0 0 = 1 := by rw [ha, one_mul] at h00; exact h00
        left
        constructor
        · ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hA11, hA01, hA10]
        · ext i j; fin_cases i <;> fin_cases j <;> simp [hb, hB11, hB01, hB10]
      · have ha : A 0 0 = -1 := eq_neg_of_add_eq_zero_left hAm1
        have hb : B 0 0 = -1 := by
          rw [ha] at h00
          linear_combination -h00
        right
        constructor
        · ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hA11, hA01, hA10]
        · ext i j; fin_cases i <;> fin_cases j <;> simp [hb, hB11, hB01, hB10]
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · ext i j; fin_cases i <;> fin_cases j <;> simp [kronecker2x2]
      · ext i j; fin_cases i <;> fin_cases j <;> simp [kronecker2x2]
  · intro k₁ k₂ hk₁ hk₂ hpar
    have hsq : ((-1 : ℤ) ^ 2) = 1 := by norm_num
    rw [hsq, one_mul, ← pow_add]
    have hev : Even ((k₁ - 2) + (k₂ - 2)) := Nat.even_iff.mpr (by omega)
    exact hev.neg_one_pow
  · intro S
    have hpos : ∀ τ : Fin d, 0 < wt.k τ - 1 := fun τ => by
      have := wt.hk_ge τ
      omega
    refine ⟨?_, ?_, ?_⟩
    · exact Finset.sum_le_sum_of_subset (Finset.subset_univ S)
    · constructor
      · intro h0
        rw [HilbertWeight.asaiSubsetHT, Finset.sum_eq_zero_iff] at h0
        rw [Finset.eq_empty_iff_forall_notMem]
        intro τ hτ
        have := h0 τ hτ
        have := hpos τ
        omega
      · rintro rfl
        simp [HilbertWeight.asaiSubsetHT]
    · constructor
      · intro hfull
        have hsplit :
            wt.asaiSubsetHT S + ∑ τ ∈ Sᶜ, (wt.k τ - 1) = wt.W_As := by
          simpa [HilbertWeight.asaiSubsetHT, HilbertWeight.W_As] using
            (Finset.sum_add_sum_compl S (fun τ => wt.k τ - 1))
        have hc0 : ∑ τ ∈ Sᶜ, (wt.k τ - 1) = 0 := by omega
        rw [Finset.sum_eq_zero_iff] at hc0
        rw [Finset.eq_univ_iff_forall]
        intro τ
        by_contra hnot
        have hmem : τ ∈ Sᶜ := Finset.mem_compl.mpr hnot
        have := hc0 τ hmem
        have := hpos τ
        omega
      · rintro rfl
        rfl

/-- Proved counterpart of `thm_6_6_asai_real_quadratic`. -/
theorem thm_6_6_asai_real_quadratic_proved
    {d : ℕ} (inp : HilbertAsaiInput d) :
    (∀ ℓ : ℕ, Nat.Prime ℓ → inp.monodromyDim ℓ = 1 + 3 * inp.R_hilb) ∧
    1 + 3 * inp.R_hilb ≤ inp.trdeg ∧
    (d = 2 → inp.R_hilb = 2 * inp.fixedDeg →
      inp.noriDim ≤ 1 + inp.fixedDeg * Module.finrank ℚ (so4LieSubmodule ℚ) →
      inp.trdeg = 1 + 6 * inp.fixedDeg ∧
      inp.noriDim = 1 + 6 * inp.fixedDeg ∧
      inp.mtDim = 1 + 6 * inp.fixedDeg ∧
      (inp.fixedDeg = 1 → inp.trdeg = 7)) := by
  have hmono : ∀ ℓ : ℕ, Nat.Prime ℓ → inp.monodromyDim ℓ = 1 + 3 * inp.R_hilb :=
    prop_6_1_lem_6_2_thm_6_3_hilbert_monodromy_proved inp
  have hlow : 1 + 3 * inp.R_hilb ≤ inp.trdeg := by
    have hm2 := hmono 2 Nat.prime_two
    have := inp.h_oaim_lower
    omega
  refine ⟨hmono, hlow, ?_⟩
  intro _ hR hupper
  rw [so4_finrank_eq ℚ (by norm_num)] at hupper
  have hmt : inp.mtDim = 1 + 3 * inp.R_hilb := hilbert_mtDim_eq inp
  have hle := inp.h_trdeg_le_nori
  refine ⟨by omega, by omega, by omega, fun h1 => by omega⟩

/-- Proved counterpart of `affine_basis_matrix_det_odd`. -/
theorem affine_basis_matrix_det_odd_proved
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
  have htrans : ∀ δ : Fin d → ZMod 2, IsF2AffineBasis (fun j => δ + ε j) := by
    intro δ
    unfold IsF2AffineBasis
    have heq : (fun j : Fin d => (δ + ε j.succ) - (δ + ε 0)) = (fun j : Fin d => ε j.succ - ε 0) := by
      funext j
      exact add_sub_add_left_eq_sub (ε j.succ) (ε 0) δ
    rw [heq]
    exact hε
  have hdet_mod2 : ((affineExponentMatrix ε).det : ZMod 2) = 1 := by
    let φ : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
    let M : Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod 2) := (affineExponentMatrix ε).map φ
    have hmap : ((affineExponentMatrix ε).det : ZMod 2) = M.det := by
      change φ (affineExponentMatrix ε).det = M.det
      exact φ.map_det (affineExponentMatrix ε)
    rw [hmap]
    have hM0 : ∀ j : Fin (d + 1), M j 0 = 1 := by
      intro j
      simp [M, φ, affineExponentMatrix]
    have hMsucc : ∀ (j : Fin (d + 1)) (τ : Fin d), M j τ.succ = ε j τ := by
      intro j τ
      simp [M, φ, affineExponentMatrix]
    have hdet_ne : M.det ≠ 0 := by
      intro hdet0
      obtain ⟨c, hc_ne, hcM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet0
      have hc0_sum : ∑ j : Fin (d + 1), c j = 0 := by
        have h0 := congrFun hcM 0
        simpa [Matrix.vecMul, dotProduct, hM0] using h0
      have hc0_eq : c 0 = -∑ j : Fin d, c j.succ := by
        rw [Fin.sum_univ_succ] at hc0_sum
        exact eq_neg_of_add_eq_zero_left hc0_sum
      have hcomb : ∑ j : Fin d, c j.succ • (ε j.succ - ε 0) = 0 := by
        ext τ
        have hτ := congrFun hcM τ.succ
        simp only [Matrix.vecMul, dotProduct, hMsucc, Pi.zero_apply] at hτ
        rw [Fin.sum_univ_succ, hc0_eq] at hτ
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply]
        calc
          ∑ j : Fin d, c j.succ * (ε j.succ τ - ε 0 τ)
            = (∑ j : Fin d, c j.succ * ε j.succ τ) - (∑ j : Fin d, c j.succ) * ε 0 τ := by
                simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
          _ = -(∑ j : Fin d, c j.succ) * ε 0 τ + ∑ j : Fin d, c j.succ * ε j.succ τ := by ring
          _ = 0 := hτ
      have hsucc0 : ∀ j : Fin d, c j.succ = 0 :=
        Fintype.linearIndependent_iff.mp hε (fun j => c j.succ) hcomb
      have hc_zero : c = 0 := by
        ext j
        refine Fin.cases ?_ ?_ j
        · rw [hc0_eq]
          simp [hsucc0]
        · exact hsucc0
      exact hc_ne hc_zero
    generalize hval : M.det = x at hdet_ne ⊢
    fin_cases x
    · exact absurd rfl hdet_ne
    · rfl
  have hdet_ne : (affineExponentMatrix ε).det ≠ 0 := by
    intro h0
    have h1 : ((0 : ℤ) : ZMod 2) = 1 := by rw [← h0]; exact hdet_mod2
    norm_num at h1
  refine ⟨htrans, hdet_mod2, hdet_ne, ?_⟩
  intro v
  refine ⟨v ᵥ* (affineExponentMatrix ε).adjugate, ?_⟩
  intro col
  have hmul : (v ᵥ* (affineExponentMatrix ε).adjugate) ᵥ* affineExponentMatrix ε =
      (affineExponentMatrix ε).det • v := by
    rw [Matrix.vecMul_vecMul, Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one]
  have hcol := congrFun hmul col
  simpa [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] using hcol.symm

/-- Proved counterpart of `segre_flattening_and_partial_conj_basis`. -/
theorem segre_flattening_and_partial_conj_basis_proved
    (K : Type*) [Field K] (hchar : (2 : K) ≠ 0) (d : ℕ) :
    (∀ v : (Fin d → Bool) → K, IsPureTensor v →
      ∀ (S : Finset (Fin d)) (η₁ η₂ ξ₁ ξ₂ : Fin d → Bool),
        flatteningMinor v S η₁ η₂ ξ₁ ξ₂ = 0) ∧
    (∀ (τ : Fin d) (lam v : (Fin d → Bool) → K),
      partialConj τ (fun η => lam η * v η) = fun η => lam η * partialConj τ v η) ∧
    (∀ c_p c_m : K, c_p ≠ 0 → c_m ≠ 0 →
      (!![c_p, c_p; c_m, -c_m] : Matrix (Fin 2) (Fin 2) K).det = -2 * c_p * c_m ∧
      (!![c_p, c_p; c_m, -c_m] : Matrix (Fin 2) (Fin 2) K).det ≠ 0) ∧
    (∀ κ : ℕ, 2 * ∑ S : Finset (Fin d), (κ - 1) * S.card = 2 ^ d * (d * (κ - 1))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro v ⟨s, c, hv⟩ S η₁ η₂ ξ₁ ξ₂
    have hmerge : ∀ a b : Fin d → Bool,
        v (fun i => if i ∈ S then a i else b i) =
          s * ((∏ i ∈ S, c i (a i)) * (∏ i ∈ Sᶜ, c i (b i))) := by
      intro a b
      rw [hv, ← Finset.prod_mul_prod_compl S]
      congr 1
      congr 1
      · refine Finset.prod_congr rfl (fun i hi => ?_)
        simp [hi]
      · refine Finset.prod_congr rfl (fun i hi => ?_)
        have hnot : i ∉ S := Finset.mem_compl.mp hi
        simp [hnot]
    simp only [flatteningMinor, hmerge]
    ring
  · intro τ lam v
    funext η
    simp only [partialConj]
    split_ifs <;> ring
  · intro c_p c_m hp hm
    have hdet : (!![c_p, c_p; c_m, -c_m] : Matrix (Fin 2) (Fin 2) K).det = -2 * c_p * c_m := by
      simp [Matrix.det_fin_two]
      ring
    refine ⟨hdet, ?_⟩
    rw [hdet]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hchar) hp) hm
  · intro κ
    have hsum_compl : ∑ S : Finset (Fin d), S.card = ∑ S : Finset (Fin d), Sᶜ.card := by
      refine Fintype.sum_equiv
        ⟨fun S : Finset (Fin d) => Sᶜ, fun S => Sᶜ, compl_compl, compl_compl⟩ _ _
        (fun S => by simp [compl_compl])
    have h2sum : 2 * ∑ S : Finset (Fin d), S.card = 2 ^ d * d := by
      calc
        2 * ∑ S : Finset (Fin d), S.card
          = (∑ S : Finset (Fin d), S.card) + (∑ S : Finset (Fin d), Sᶜ.card) := by
              rw [two_mul, ← hsum_compl]
        _ = ∑ S : Finset (Fin d), (S.card + Sᶜ.card) := (Finset.sum_add_distrib).symm
        _ = ∑ _S : Finset (Fin d), d := by
              refine Finset.sum_congr rfl (fun S _ => ?_)
              simp
        _ = 2 ^ d * d := by
              simp [Fintype.card_finset]
    calc
      2 * ∑ S : Finset (Fin d), (κ - 1) * S.card
        = (κ - 1) * (2 * ∑ S : Finset (Fin d), S.card) := by
            rw [← Finset.mul_sum]; ring
      _ = (κ - 1) * (2 ^ d * d) := by rw [h2sum]
      _ = 2 ^ d * (d * (κ - 1)) := by ring

/-- Proved counterpart of `thm_4_hilbert_L_effectiveness`. -/
theorem thm_4_hilbert_L_effectiveness_proved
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
  have hprop_all : ∀ (ε : Fin d → ZMod 2) (m : ℕ),
      1 ≤ m → m ≤ sh.κ - 1 → sh.L_hilb ε m ≠ 0 →
      AlgProportional k (sh.L_hilb ε m)
        (sh.t ^ ((d : ℤ) * ((m : ℤ) - (sh.κ : ℤ) + 1)) * sh.alpha (sh.delta + ε)) := by
    intro ε m hm1 hm2 hne
    have h1 := sh.h_shimura_L ε m hm1 hm2 hne
    have h2 := algProportional_symm (sh.h_bsw_bridge ε)
    let e : ℤ := (d : ℤ) * ((m : ℤ) - (sh.κ : ℤ) + 1)
    have h2' := algProportional_mul_left (zpow_ne_zero e sh.ht_ne) h2
    have hexp :
        sh.t ^ e * (sh.t ^ (d * (sh.κ - 1)) * sh.shimuraU ε) =
          sh.t ^ (d * m) * sh.shimuraU ε := by
      rw [← mul_assoc, ← zpow_natCast sh.t (d * (sh.κ - 1)), ← zpow_add₀ sh.ht_ne,
        ← zpow_natCast sh.t (d * m)]
      congr 2
      have hκ : 4 ≤ sh.κ := sh.hκ_ge
      have hsub : ((sh.κ - 1 : ℕ) : ℤ) = (sh.κ : ℤ) - 1 := by omega
      push_cast
      rw [hsub]
      simp only [e]
      ring
    rw [hexp] at h2'
    exact algProportional_trans h1 h2'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ε m hm1 hm2 hne
    have hprop := hprop_all ε m hm1 hm2 hne
    refine ⟨hprop, ?_⟩
    intro hm_le heff
    rw [sh.eff_of_prop hprop, sh.eff_iff_lt_top] at heff
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt heff)
    have hlow := sh.alpha_lower (sh.delta + ε) ((d : ℤ) * ((m : ℤ) - (sh.κ : ℤ) + 1)) n
      (le_of_eq hn.symm)
    have hd2 : (2 : ℤ) ≤ (d : ℤ) := by exact_mod_cast sh.hd
    have hκ4 : (4 : ℤ) ≤ (sh.κ : ℤ) := by exact_mod_cast sh.hκ_ge
    have hml : (m : ℤ) ≤ (sh.κ : ℤ) - 2 := by omega
    have hneg : (d : ℤ) * ((m : ℤ) - (sh.κ : ℤ) + 1) < 0 := by nlinarith
    linarith [hlow.1]
  · intro ε
    have hne := sh.h_top_ne_zero ε
    have hκ4 : 4 ≤ sh.κ := sh.hκ_ge
    have hprop := hprop_all ε (sh.κ - 1) (by omega) le_rfl hne
    have hexp0 : (d : ℤ) * (((sh.κ - 1 : ℕ) : ℤ) - (sh.κ : ℤ) + 1) = 0 := by
      have hsub : ((sh.κ - 1 : ℕ) : ℤ) = (sh.κ : ℤ) - 1 := by omega
      rw [hsub]; ring
    rw [hexp0, zpow_zero, one_mul] at hprop
    have hdeg_eq : sh.wanDeg (sh.L_hilb ε (sh.κ - 1)) = sh.wanDeg (sh.alpha (sh.delta + ε)) :=
      sh.deg_of_prop hprop
    have hup : sh.wanDeg (sh.alpha (sh.delta + ε)) ≤ ((1 + d * (sh.κ - 1) : ℕ) : WithTop ℕ) :=
      sh.alpha_upper (sh.delta + ε)
    have hlt : sh.wanDeg (sh.alpha (sh.delta + ε)) < ⊤ :=
      lt_of_le_of_lt hup (WithTop.coe_lt_top _)
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hlt)
    have hn_le : n ≤ 1 + d * (sh.κ - 1) := by
      have h1 : (n : WithTop ℕ) ≤ ((1 + d * (sh.κ - 1) : ℕ) : WithTop ℕ) :=
        hn.trans_le hup
      exact WithTop.coe_le_coe.mp h1
    have hlow := sh.alpha_lower (sh.delta + ε) 0 n (by
      rw [zpow_zero, one_mul, ← hn]
      exact le_rfl)
    have hn_ge : 1 + d * (sh.κ - 1) ≤ n := by omega
    have hn_eq : n = 1 + d * (sh.κ - 1) := le_antisymm hn_le hn_ge
    have hdeg : sh.wanDeg (sh.L_hilb ε (sh.κ - 1)) = ((1 + d * (sh.κ - 1) : ℕ) : WithTop ℕ) := by
      rw [hdeg_eq, ← hn, hn_eq]
      rfl
    refine ⟨hne, ?_, hdeg⟩
    rw [sh.eff_iff_lt_top, hdeg]
    exact WithTop.coe_lt_top _
  · intro ℓ hℓ
    rw [prop_6_1_lem_6_2_thm_6_3_hilbert_monodromy_proved asai ℓ hℓ, hR_d]
  · rw [hilbert_mtDim_eq asai, hR_d]

end SiegelHilbert118
end
end
