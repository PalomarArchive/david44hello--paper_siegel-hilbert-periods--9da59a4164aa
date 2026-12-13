/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import SiegelHilbert118.Defs.Basic
public import SiegelHilbert118.Defs.Hypotheses
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Tactic

/-! # Proofs for Sections 4--5: Petersson Pairing, Standard $L$-Values, and Effectiveness

Proofs for all 9 declarations of Sections 4--5:
- `prop_4_1_petersson_quadric_proved`
- `prop_4_2_complementary_minor_proved`
- `critical_std_char_proved`
- `darboux_monomials_algebraicIndependent_proved`
- `thm_2_darboux_and_std_L_proved`
- `quadric_irreducible_and_no_hth_root_proved`
- `lem_5_1_and_5_2_translation_weights_proved`
- `thm_5_3_weighted_degree_rings_proved`
- `thm_3_std_L_effectiveness_proved` -/

@[expose] public section
noncomputable section

namespace SiegelHilbert118

open Matrix Finset

/-! ### Algebraic Proportionality (`~`) Helpers -/

private lemma algProp_of_eq {C : Type*} [Field C] {k : Subfield C} {u v : C}
    (hu : u ≠ 0) (heq : u = v) : AlgProportional k u v := by
  subst heq
  exact ⟨hu, hu, by rw [div_self hu]; exact k.one_mem⟩

private lemma algProp_symm {C : Type*} [Field C] {k : Subfield C} {u v : C}
    (h : AlgProportional k u v) : AlgProportional k v u := by
  rcases h with ⟨hu, hv, hdiv⟩
  refine ⟨hv, hu, ?_⟩
  have : v / u = (u / v)⁻¹ := (inv_div u v).symm
  rw [this]
  exact k.inv_mem hdiv

private lemma algProp_trans {C : Type*} [Field C] {k : Subfield C} {u v w : C}
    (h1 : AlgProportional k u v) (h2 : AlgProportional k v w) : AlgProportional k u w := by
  rcases h1 with ⟨hu, hv, hd1⟩
  rcases h2 with ⟨_, hw, hd2⟩
  refine ⟨hu, hw, ?_⟩
  have : u / w = (u / v) * (v / w) := by field_simp [hv]
  rw [this]
  exact k.mul_mem hd1 hd2

private lemma algProp_mul_left {C : Type*} [Field C] {k : Subfield C} {a u v : C}
    (ha : a ≠ 0) (h : AlgProportional k u v) : AlgProportional k (a * u) (a * v) := by
  rcases h with ⟨hu, hv, hdiv⟩
  refine ⟨mul_ne_zero ha hu, mul_ne_zero ha hv, ?_⟩
  have : (a * u) / (a * v) = u / v := mul_div_mul_left u v ha
  rw [this]
  exact hdiv

private lemma algProp_zpow_cancel {C : Type*} [Field C] {k : Subfield C} {t u v : C}
    (ht : t ≠ 0) (a b : ℤ) (h : AlgProportional k u (t ^ a * v)) :
    AlgProportional k (t ^ b * u) (t ^ (b + a) * v) := by
  have h1 := algProp_mul_left (zpow_ne_zero b ht) h
  rcases h1 with ⟨h1u, h1v, h1d⟩
  refine ⟨h1u, ?_, ?_⟩
  · rwa [← mul_assoc, ← zpow_add₀ ht] at h1v
  · rwa [← mul_assoc, ← zpow_add₀ ht] at h1d

/-! ### Proposition 4.1 and Proposition 4.2 -/

theorem prop_4_1_petersson_quadric_proved
    {C : Type*} [Field C] {k : Subfield C}
    (inp : SiegelStdLInput C k) :
    (∀ a₁ a₂ c₁ c₂ : C,
      let X : Fin 4 → C := ![a₁, a₂, c₁, c₂]
      dotProduct X ((symplecticJ C * bettiFInf C) *ᵥ X) = -2 * (a₁ * c₁ + a₂ * c₂)) ∧
    ((inp.t ^ (2 * inp.κ - 3))⁻¹ • (-(symplecticJ C) * inp.P.transpose * symplecticJ C)) * inp.P = 1 ∧
    AlgProportional k (peterssonQuadric inp.P) (inp.t ^ (2 * (2 * inp.κ - 3)) * inp.I_norm) ∧
    AlgProportional k (peterssonQuadric inp.P) (inp.t ^ (2 * (2 * inp.κ - 3) + 3) * inp.N_norm) := by
  refine ⟨?_, ?_, inp.hq_I, ?_⟩
  · intro a₁ a₂ c₁ c₂
    simp [symplecticJ, bettiFInf, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  · have hJsq : -(symplecticJ C) * symplecticJ C = (1 : Matrix (Fin 4) (Fin 4) C) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [symplecticJ, Matrix.mul_apply, Fin.sum_univ_four]
    have htw : inp.t ^ (2 * inp.κ - 3) ≠ 0 := pow_ne_zero _ inp.ht_ne
    calc
      ((inp.t ^ (2 * inp.κ - 3))⁻¹ • (-(symplecticJ C) * inp.P.transpose * symplecticJ C)) * inp.P
        = (inp.t ^ (2 * inp.κ - 3))⁻¹ • (-(symplecticJ C) * (inp.P.transpose * symplecticJ C * inp.P)) := by
            rw [Matrix.smul_mul]; simp [Matrix.mul_assoc]
      _ = (inp.t ^ (2 * inp.κ - 3))⁻¹ • (-(symplecticJ C) * ((inp.t ^ (2 * inp.κ - 3)) • symplecticJ C)) := by
            rw [inp.hP_symp]
      _ = ((inp.t ^ (2 * inp.κ - 3))⁻¹ * inp.t ^ (2 * inp.κ - 3)) • (-(symplecticJ C) * symplecticJ C) := by
            rw [Matrix.mul_smul, smul_smul]
      _ = 1 := by rw [inv_mul_cancel₀ htw, hJsq, one_smul]
  · have hstep : AlgProportional k (inp.t ^ (2 * (2 * inp.κ - 3)) * inp.I_norm)
        (inp.t ^ (2 * (2 * inp.κ - 3) + 3) * inp.N_norm) := by
      have h1 := algProp_mul_left (pow_ne_zero (2 * (2 * inp.κ - 3)) inp.ht_ne) inp.hI_N
      simpa [mul_assoc, pow_add] using h1
    exact algProp_trans inp.hq_I hstep

theorem prop_4_2_complementary_minor_proved
    {R : Type*} [CommRing R] (μ : R) (P : Matrix (Fin 4) (Fin 4) R)
    (hP : P * symplecticJ R * P.transpose = μ • symplecticJ R) :
    (P 0 0 * P 1 1 - P 1 0 * P 0 1) * (P 2 0 * P 3 3 - P 3 0 * P 2 3) -
    (P 0 0 * P 1 3 - P 1 0 * P 0 3) * (P 2 0 * P 3 1 - P 3 0 * P 2 1) =
    μ * peterssonQuadric P := by
  let r : Fin 4 → R := ![-P 1 0, P 0 0, 0, 0]
  let s : Fin 4 → R := ![0, 0, -P 3 0, P 2 0]
  have heq : dotProduct r ((P * symplecticJ R * P.transpose) *ᵥ s) =
      dotProduct r ((μ • symplecticJ R) *ᵥ s) := by
    rw [hP]
  have hrhs : dotProduct r ((μ • symplecticJ R) *ᵥ s) = μ * peterssonQuadric P := by
    simp [r, s, symplecticJ, peterssonQuadric, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  have hlhs : dotProduct r ((P * symplecticJ R * P.transpose) *ᵥ s) =
      (P 0 0 * P 1 1 - P 1 0 * P 0 1) * (P 2 0 * P 3 3 - P 3 0 * P 2 3) -
      (P 0 0 * P 1 3 - P 1 0 * P 0 3) * (P 2 0 * P 3 1 - P 3 0 * P 2 1) := by
    simp [r, s, symplecticJ, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  rw [← hlhs, heq, hrhs]

/-! ### Theorem 4.3 (Critical Range & Darboux Specialization Algebraic Independence) -/

theorem critical_std_char_proved (κ : ℕ) (hκ : 4 ≤ κ) (hκ_even : Even κ) (s : ℤ) :
    (stdGammaRegular κ s ∧ stdGammaRegular κ (1 - s)) ↔ IsCriticalStd κ s := by
  obtain ⟨k, hk⟩ := hκ_even
  unfold stdGammaRegular IsCriticalStd IsCriticalStdPos IsCriticalStdNeg
  constructor
  · rintro ⟨⟨hlo, hpos_or_odd⟩, ⟨hhi, hneg_or_odd⟩⟩
    by_cases hs : 0 < s
    · left
      have hev : Even s := by
        rcases hneg_or_odd with h1 | hodd
        · omega
        · obtain ⟨m, hm⟩ := hodd
          refine ⟨-m, ?_⟩; omega
      obtain ⟨m, hm⟩ := hev
      refine ⟨⟨m, hm⟩, ?_, ?_⟩ <;> omega
    · right
      have hodd : Odd s := by
        rcases hpos_or_odd with h1 | hodd
        · omega
        · exact hodd
      obtain ⟨m, hm⟩ := hodd
      refine ⟨⟨m, hm⟩, ?_, ?_⟩ <;> omega
  · rintro (⟨⟨m, hm⟩, h2, hhi⟩ | ⟨⟨m, hm⟩, hlo, h1⟩)
    · refine ⟨⟨?_, Or.inl (by omega)⟩, ⟨?_, Or.inr ⟨-m, by omega⟩⟩⟩ <;> omega
    · refine ⟨⟨?_, Or.inr ⟨m, hm⟩⟩, ⟨?_, Or.inl (by omega)⟩⟩ <;> omega

private def darbouxExpMap (r : ℕ) :
    (Option (Fin r × Fin 3) →₀ ℕ) →+ (Option (Fin r × Fin 4) →₀ ℕ) :=
  (Finsupp.linearCombination ℕ (fun idx : Option (Fin r × Fin 3) =>
    match idx with
    | none => (Finsupp.single (none : Option (Fin r × Fin 4)) (1 : ℕ))
    | some (i, 0) => Finsupp.single (some (i, (0 : Fin 4))) 1 + Finsupp.single (some (i, 1)) 1
    | some (i, 1) => Finsupp.single (some (i, (2 : Fin 4))) 1 + Finsupp.single (some (i, 3)) 1
    | some (i, 2) => Finsupp.single (some (i, (0 : Fin 4))) 1 + Finsupp.single (some (i, 2)) 1)).toAddMonoidHom

private lemma darbouxExpMap_single (r : ℕ) (idx : Option (Fin r × Fin 3)) (c : ℕ) :
    darbouxExpMap r (Finsupp.single idx c) =
      c • match idx with
      | none => (Finsupp.single (none : Option (Fin r × Fin 4)) (1 : ℕ))
      | some (i, 0) => Finsupp.single (some (i, (0 : Fin 4))) 1 + Finsupp.single (some (i, 1)) 1
      | some (i, 1) => Finsupp.single (some (i, (2 : Fin 4))) 1 + Finsupp.single (some (i, 3)) 1
      | some (i, 2) => Finsupp.single (some (i, (0 : Fin 4))) 1 + Finsupp.single (some (i, 2)) 1 := by
  simp [darbouxExpMap]

private lemma darbouxExpMap_apply_none (r : ℕ) (m : Option (Fin r × Fin 3) →₀ ℕ) :
    darbouxExpMap r m none = m none := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single idx c =>
    rw [darbouxExpMap_single]
    rcases idx with _ | ⟨i, j⟩
    · simp
    · fin_cases j <;> simp

private lemma darbouxExpMap_apply_1 (r : ℕ) (m : Option (Fin r × Fin 3) →₀ ℕ) (i : Fin r) :
    darbouxExpMap r m (some (i, 1)) = m (some (i, 0)) := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single idx c =>
    rw [darbouxExpMap_single]
    rcases idx with _ | ⟨i', j⟩
    · simp
    · fin_cases j <;> simp [Finsupp.single_apply]

private lemma darbouxExpMap_apply_3 (r : ℕ) (m : Option (Fin r × Fin 3) →₀ ℕ) (i : Fin r) :
    darbouxExpMap r m (some (i, 3)) = m (some (i, 1)) := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single idx c =>
    rw [darbouxExpMap_single]
    rcases idx with _ | ⟨i', j⟩
    · simp
    · fin_cases j <;> simp [Finsupp.single_apply]

private lemma darbouxExpMap_apply_0 (r : ℕ) (m : Option (Fin r × Fin 3) →₀ ℕ) (i : Fin r) :
    darbouxExpMap r m (some (i, 0)) = m (some (i, 0)) + m (some (i, 2)) := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]; ring
  | single idx c =>
    rw [darbouxExpMap_single]
    rcases idx with _ | ⟨i', j⟩
    · simp
    · fin_cases j <;> simp [Finsupp.single_apply]

private lemma darbouxExpMap_injective (r : ℕ) : Function.Injective (darbouxExpMap r) := by
  intro m₁ m₂ h
  ext idx
  rcases idx with _ | ⟨i, j⟩
  · have := congrArg (fun f => f none) h
    simpa [darbouxExpMap_apply_none] using this
  · fin_cases j
    · have := congrArg (fun f => f (some (i, 1))) h
      simpa [darbouxExpMap_apply_1] using this
    · have := congrArg (fun f => f (some (i, 3))) h
      simpa [darbouxExpMap_apply_3] using this
    · have h0 := congrArg (fun f => f (some (i, 0))) h
      have h1 := congrArg (fun f => f (some (i, 1))) h
      simp only [darbouxExpMap_apply_0, darbouxExpMap_apply_1] at h0 h1
      change m₁ (some (i, 2)) = m₂ (some (i, 2))
      omega

theorem darboux_monomials_algebraicIndependent_proved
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
  constructor
  · intro s x y z h w hx hy
    have hdet : (darbouxSpecMatrix s x y z h w).det = s ^ (2 * w) := by
      simp [darbouxSpecMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
        Fin.succAbove]
      have hsq : s ^ w * s ^ w = s ^ (2 * w) := by rw [← pow_add, two_mul]
      calc
        x * (y * (s ^ w * x⁻¹ * (s ^ w * y⁻¹)))
          = (x * x⁻¹) * (y * y⁻¹) * (s ^ w * s ^ w) := by ring
        _ = s ^ (2 * w) := by rw [mul_inv_cancel₀ hx, mul_inv_cancel₀ hy, hsq]; ring
    refine ⟨?_, hdet, ?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [darbouxSpecMatrix, symplecticJ, Matrix.mul_apply, Fin.sum_univ_four] <;>
        field_simp [hx, hy] <;> ring
    · intro hs; rw [hdet]; exact pow_ne_zero _ hs
    · simp [blockA, darbouxSpecMatrix, Matrix.det_fin_two]
    · simp [blockC, darbouxSpecMatrix, Matrix.det_fin_two]
    · simp [peterssonQuadric, darbouxSpecMatrix]
  · let f : Option (Fin r × Fin 3) → MvPolynomial (Option (Fin r × Fin 4)) K :=
      fun idx =>
        match idx with
        | none => MvPolynomial.X none
        | some (i, 0) => MvPolynomial.X (some (i, 0)) * MvPolynomial.X (some (i, 1))
        | some (i, 1) => MvPolynomial.X (some (i, 2)) * MvPolynomial.X (some (i, 3))
        | some (i, 2) => MvPolynomial.X (some (i, 0)) * MvPolynomial.X (some (i, 2))
    have hmon : ∀ m : Option (Fin r × Fin 3) →₀ ℕ,
        MvPolynomial.aeval f (MvPolynomial.monomial m (1 : K)) =
          MvPolynomial.monomial (darbouxExpMap r m) (1 : K) := by
      intro m
      induction m using Finsupp.induction_linear with
      | zero => simp
      | add m₁ m₂ hm₁ hm₂ =>
        have hmul : MvPolynomial.monomial (m₁ + m₂) (1 : K) =
            MvPolynomial.monomial m₁ (1 : K) * MvPolynomial.monomial m₂ (1 : K) := by
          rw [MvPolynomial.monomial_mul_monomial, mul_one]
        rw [hmul, map_mul, hm₁, hm₂, MvPolynomial.monomial_mul_monomial, mul_one, map_add]
      | single idx c =>
        have h1 : MvPolynomial.monomial (Finsupp.single idx c) (1 : K) = (MvPolynomial.X idx) ^ c := by
          rw [MvPolynomial.X_pow_eq_monomial]
        rw [h1, map_pow, MvPolynomial.aeval_X]
        have hbase : f idx = MvPolynomial.monomial (darbouxExpMap r (Finsupp.single idx 1)) (1 : K) := by
          rw [darbouxExpMap_single, one_smul]
          rcases idx with _ | ⟨i, j⟩
          · simp [f, MvPolynomial.X]
          · fin_cases j <;>
              simp [f, MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
        rw [hbase, MvPolynomial.monomial_pow, one_pow]
        congr 1
        rw [← map_nsmul, Finsupp.smul_single, smul_eq_mul, mul_one]
    have haeval : ∀ P : MvPolynomial (Option (Fin r × Fin 3)) K,
        MvPolynomial.aeval f P =
          ∑ m ∈ P.support, MvPolynomial.monomial (darbouxExpMap r m) (P.coeff m) := by
      intro P
      conv_lhs => rw [P.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hcm : MvPolynomial.monomial m (P.coeff m) =
          MvPolynomial.C (P.coeff m) * MvPolynomial.monomial m (1 : K) := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      rw [hcm, map_mul, MvPolynomial.aeval_C, hmon, MvPolynomial.algebraMap_eq,
          MvPolynomial.C_mul_monomial, mul_one]
    rw [algebraicIndependent_iff_injective_aeval]
    intro P Q hPQ
    change MvPolynomial.aeval f P = MvPolynomial.aeval f Q at hPQ
    have hsub : MvPolynomial.aeval f (P - Q) = 0 := by rw [map_sub, hPQ, sub_self]
    suffices h0 : P - Q = 0 from sub_eq_zero.mp h0
    ext m
    have hc := congrArg (fun R => R.coeff (darbouxExpMap r m)) hsub
    rw [haeval, MvPolynomial.coeff_sum] at hc
    simp only [MvPolynomial.coeff_monomial, AddMonoidAlgebra.coeff_zero] at hc
    have hsum : ∑ m' ∈ (P - Q).support,
        (if darbouxExpMap r m' = darbouxExpMap r m then (P - Q).coeff m' else 0) =
        (P - Q).coeff m := by
      have hinj := darbouxExpMap_injective r
      simp only [hinj.eq_iff]
      by_cases hm : m ∈ (P - Q).support
      · rw [Finset.sum_ite_eq' (P - Q).support m (fun m' => (P - Q).coeff m')]
        simp [hm]
      · rw [Finset.sum_ite_eq' (P - Q).support m (fun m' => (P - Q).coeff m')]
        simp only [hm, ↓reduceIte]
        exact (MvPolynomial.notMem_support_iff.mp hm).symm
    rw [hsum] at hc
    simpa using hc

/-! ### Theorem 2 / Theorem 4.3 -/

theorem thm_2_darboux_and_std_L_proved
    {C : Type*} [Field C] {k : Subfield C}
    (inp : SiegelStdLInput C k) :
    let w : ℕ := 2 * inp.κ - 3
    AlgProportional k inp.cPlusW (inp.t ^ (-(w : ℤ)) * peterssonQuadric inp.P) ∧
    AlgProportional k inp.cMinusW (inp.t ^ (-(w : ℤ)) * peterssonQuadric inp.P) ∧
    (∀ m : ℕ, IsCriticalStdPos inp.κ (m : ℤ) →
      AlgProportional k (inp.L_std (m : ℤ)) (inp.t ^ (3 * (m : ℤ)) * inp.cPlusW) ∧
      AlgProportional k (inp.L_std (m : ℤ)) (inp.t ^ (3 * (m : ℤ) - (w : ℤ)) * peterssonQuadric inp.P) ∧
      AlgProportional k (inp.L_std_tw m) (inp.t ^ (3 * (m : ℤ) - (w : ℤ)) * peterssonQuadric inp.P) ∧
      AlgProportional k (inp.L_std (1 - (m : ℤ))) (inp.t ^ (2 * (1 - (m : ℤ))) * inp.cMinusW) ∧
      AlgProportional k (inp.L_std (1 - (m : ℤ)))
        (inp.t ^ (2 * (1 - (m : ℤ)) - (w : ℤ)) * peterssonQuadric inp.P)) := by
  dsimp only
  let w : ℕ := 2 * inp.κ - 3
  have ht : inp.t ≠ 0 := inp.ht_ne
  have hminor := prop_4_2_complementary_minor_proved (inp.t ^ w) inp.P inp.hP_symp_right
  have hcW_eq : (inp.t ^ (2 * w))⁻¹ * (inp.t ^ w * peterssonQuadric inp.P) =
      inp.t ^ (-(w : ℤ)) * peterssonQuadric inp.P := by
    rw [← mul_assoc]
    congr 1
    have h2w : (inp.t ^ (2 * w))⁻¹ = inp.t ^ (-(2 * (w : ℤ))) := by
      rw [zpow_neg, zpow_mul, zpow_two, zpow_natCast, ← pow_two, ← pow_mul]
    rw [h2w, ← zpow_natCast inp.t w, ← zpow_add₀ ht]
    congr 1; omega
  have hcPlusW : AlgProportional k inp.cPlusW (inp.t ^ (-(w : ℤ)) * peterssonQuadric inp.P) := by
    have h1 := inp.hcPlusW
    rw [hminor, hcW_eq] at h1
    exact h1
  have hcMinusW : AlgProportional k inp.cMinusW (inp.t ^ (-(w : ℤ)) * peterssonQuadric inp.P) :=
    algProp_trans inp.hcMinusW hcPlusW
  have hq_N : AlgProportional k (peterssonQuadric inp.P) (inp.t ^ (2 * w + 3) * inp.N_norm) :=
    (prop_4_1_petersson_quadric_proved inp).2.2.2
  have hN_q : AlgProportional k inp.N_norm (inp.t ^ (-((2 * w + 3 : ℕ) : ℤ)) * peterssonQuadric inp.P) := by
    have hs := algProp_symm hq_N
    have hmul := algProp_mul_left (zpow_ne_zero (-((2 * w + 3 : ℕ) : ℤ)) ht) hs
    have hcancel : inp.t ^ (-((2 * w + 3 : ℕ) : ℤ)) * (inp.t ^ (2 * w + 3) * inp.N_norm) = inp.N_norm := by
      rw [← mul_assoc, ← zpow_natCast inp.t (2 * w + 3), ← zpow_add₀ ht, neg_add_cancel, zpow_zero, one_mul]
    rw [hcancel] at hmul
    exact hmul
  have hw_def : (2 * inp.κ : ℤ) = (w : ℤ) + 3 := by
    have hκ := inp.hκ_ge; omega
  refine ⟨hcPlusW, hcMinusW, ?_⟩
  intro m hm
  have hL_q : ∀ Lval : C,
      AlgProportional k Lval (inp.t ^ (2 * inp.κ + 3 * m) * inp.N_norm) →
      AlgProportional k Lval (inp.t ^ (3 * (m : ℤ) - (w : ℤ)) * peterssonQuadric inp.P) := by
    intro Lval hL
    have h1 := algProp_mul_left (pow_ne_zero (2 * inp.κ + 3 * m) ht) hN_q
    have htr := algProp_trans hL h1
    have hexp : inp.t ^ (2 * inp.κ + 3 * m) *
        (inp.t ^ (-((2 * w + 3 : ℕ) : ℤ)) * peterssonQuadric inp.P) =
        inp.t ^ (3 * (m : ℤ) - (w : ℤ)) * peterssonQuadric inp.P := by
      rw [← mul_assoc, ← zpow_natCast inp.t (2 * inp.κ + 3 * m), ← zpow_add₀ ht]
      congr 2; push_cast; omega
    rwa [hexp] at htr
  have hLm_q := hL_q (inp.L_std (m : ℤ)) (inp.h_hpss m hm)
  have hLtw_q := hL_q (inp.L_std_tw m) (inp.h_hpss_tw m hm)
  have hLm_cW : AlgProportional k (inp.L_std (m : ℤ)) (inp.t ^ (3 * (m : ℤ)) * inp.cPlusW) := by
    have h1 := algProp_mul_left (zpow_ne_zero (3 * (m : ℤ)) ht) (algProp_symm hcPlusW)
    have htr := algProp_trans hLm_q (by
      have hexp : inp.t ^ (3 * (m : ℤ)) * (inp.t ^ (-(w : ℤ)) * peterssonQuadric inp.P) =
          inp.t ^ (3 * (m : ℤ) - (w : ℤ)) * peterssonQuadric inp.P := by
        rw [← mul_assoc, ← zpow_add₀ ht, sub_eq_add_neg]
      rwa [hexp] at h1)
    exact htr
  have hLj_q : AlgProportional k (inp.L_std (1 - (m : ℤ)))
      (inp.t ^ (2 * (1 - (m : ℤ)) - (w : ℤ)) * peterssonQuadric inp.P) := by
    have h1 := algProp_mul_left (zpow_ne_zero ((2 : ℤ) - 5 * (m : ℤ)) ht) hLm_q
    have htr := algProp_trans (inp.h_bocherer m hm) h1
    have hexp : inp.t ^ ((2 : ℤ) - 5 * (m : ℤ)) *
        (inp.t ^ (3 * (m : ℤ) - (w : ℤ)) * peterssonQuadric inp.P) =
        inp.t ^ (2 * (1 - (m : ℤ)) - (w : ℤ)) * peterssonQuadric inp.P := by
      rw [← mul_assoc, ← zpow_add₀ ht]; congr 2; omega
    rwa [hexp] at htr
  have hLj_cW : AlgProportional k (inp.L_std (1 - (m : ℤ)))
      (inp.t ^ (2 * (1 - (m : ℤ))) * inp.cMinusW) := by
    have h1 := algProp_mul_left (zpow_ne_zero (2 * (1 - (m : ℤ))) ht) (algProp_symm hcMinusW)
    have hexp : inp.t ^ (2 * (1 - (m : ℤ))) * (inp.t ^ (-(w : ℤ)) * peterssonQuadric inp.P) =
        inp.t ^ (2 * (1 - (m : ℤ)) - (w : ℤ)) * peterssonQuadric inp.P := by
      rw [← mul_assoc, ← zpow_add₀ ht, ← sub_eq_add_neg]
    rw [hexp] at h1
    exact algProp_trans hLj_q h1
  exact ⟨hLm_cW, hLm_q, hLtw_q, hLj_cW, hLj_q⟩

/-! ### Section 5: Quadric Irreducibility, Substitution Injectivity, UFD No-$h$-th-Root, and Phase Transition -/

theorem quadric_irreducible_and_no_hth_root_proved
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
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Irreducibility of X₀ X₂ + X₁ X₃ via finSuccEquiv K 3 (linear in X₀)
    let e := MvPolynomial.finSuccEquiv K 3
    set quad : MvPolynomial (Fin 4) K :=
      MvPolynomial.X (0 : Fin 4) * MvPolynomial.X 2 + MvPolynomial.X 1 * MvPolynomial.X 3
    have hmap : e quad =
        Polynomial.C (MvPolynomial.X (1 : Fin 3)) * Polynomial.X +
        Polynomial.C (MvPolynomial.X (0 : Fin 3) * MvPolynomial.X (2 : Fin 3)) := by
      have hX0 : e (MvPolynomial.X (0 : Fin 4)) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
      have hX1 : e (MvPolynomial.X (1 : Fin 4)) = Polynomial.C (MvPolynomial.X (0 : Fin 3)) :=
        MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 3))
      have hX2 : e (MvPolynomial.X (2 : Fin 4)) = Polynomial.C (MvPolynomial.X (1 : Fin 3)) :=
        MvPolynomial.finSuccEquiv_X_succ (j := (1 : Fin 3))
      have hX3 : e (MvPolynomial.X (3 : Fin 4)) = Polynomial.C (MvPolynomial.X (2 : Fin 3)) :=
        MvPolynomial.finSuccEquiv_X_succ (j := (2 : Fin 3))
      simp only [quad, map_add, map_mul, hX0, hX1, hX2, hX3, mul_comm Polynomial.X]
    suffices hirr : Irreducible (e quad) from (MulEquiv.irreducible_iff e.toMulEquiv).mp hirr
    rw [hmap]
    set a : MvPolynomial (Fin 3) K := MvPolynomial.X (1 : Fin 3)
    set b : MvPolynomial (Fin 3) K := MvPolynomial.X (0 : Fin 3) * MvPolynomial.X (2 : Fin 3)
    have ha_ne : a ≠ 0 := MvPolynomial.X_ne_zero _
    have hdeg1 : (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree = 1 := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · rw [Polynomial.natDegree_C_mul_X _ ha_ne]
      · rw [Polynomial.natDegree_C_mul_X _ ha_ne, Polynomial.natDegree_C]; omega
    constructor
    · intro hunit
      have h0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
      omega
    · intro p q hpq
      have hp_ne : p ≠ 0 := by
        rintro rfl; simp at hpq
        have := congrArg Polynomial.natDegree hpq
        rw [hdeg1, Polynomial.natDegree_zero] at this; omega
      have hq_ne : q ≠ 0 := by
        rintro rfl; simp at hpq
        have := congrArg Polynomial.natDegree hpq
        rw [hdeg1, Polynomial.natDegree_zero] at this; omega
      have hsum : p.natDegree + q.natDegree = 1 := by
        rw [← Polynomial.natDegree_mul hp_ne hq_ne, ← hpq, hdeg1]
      -- Helper: any divisor u of both a = X 1 and b = X 0 * X 2 in MvPolynomial (Fin 3) K is a unit
      have hcoprime : ∀ u : MvPolynomial (Fin 3) K, u ∣ a → u ∣ b → IsUnit u := by
        intro u hua hub
        let swap3 : MvPolynomial (Fin 3) K ≃+* MvPolynomial (Fin 3) K :=
          (MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 3) 1)).toRingEquiv
        let e1 : MvPolynomial (Fin 3) K ≃+* Polynomial (MvPolynomial (Fin 2) K) :=
          swap3.trans (MvPolynomial.finSuccEquiv K 2).toRingEquiv
        have he1_a : e1 a = Polynomial.X := by
          simp [a, e1, swap3, MvPolynomial.finSuccEquiv_X_zero]
        have he1_b : e1 b = Polynomial.C (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)) := by
          have h1 : MvPolynomial.finSuccEquiv K 2 (MvPolynomial.X (1 : Fin 3)) =
              Polynomial.C (MvPolynomial.X (0 : Fin 2)) :=
            MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 2))
          have h2 : MvPolynomial.finSuccEquiv K 2 (MvPolynomial.X (2 : Fin 3)) =
              Polynomial.C (MvPolynomial.X (1 : Fin 2)) :=
            MvPolynomial.finSuccEquiv_X_succ (j := (1 : Fin 2))
          have hsw2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
          simp only [b, e1, swap3, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, map_mul,
            MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, Equiv.swap_apply_left,
            hsw2, h1, h2]
        have hu_div_X : e1 u ∣ Polynomial.X := by
          rw [← he1_a]; exact map_dvd e1 hua
        have hu_div_C : e1 u ∣ Polynomial.C (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)) := by
          rw [← he1_b]; exact map_dvd e1 hub
        have hb_ne : (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) :
            MvPolynomial (Fin 2) K) ≠ 0 :=
          mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)
        obtain ⟨w, hw⟩ := hu_div_C
        have hu_ne : e1 u ≠ 0 := by
          rintro h0; rw [h0, zero_mul] at hw
          exact Polynomial.C_ne_zero.mpr hb_ne hw
        have hw_ne : w ≠ 0 := by
          rintro rfl; rw [mul_zero] at hw
          exact Polynomial.C_ne_zero.mpr hb_ne hw
        have hdeg0 : (e1 u).natDegree = 0 := by
          have hsum' : (e1 u).natDegree + w.natDegree = 0 := by
            rw [← Polynomial.natDegree_mul hu_ne hw_ne, ← hw, Polynomial.natDegree_C]
          omega
        have huC : e1 u = Polynomial.C ((e1 u).coeff 0) :=
          Polynomial.eq_C_of_natDegree_eq_zero hdeg0
        obtain ⟨v, hv⟩ := hu_div_X
        rw [huC] at hv
        have hc1 := congrArg (fun f => f.coeff 1) hv
        simp [Polynomial.coeff_C_mul] at hc1
        have hunit_c : IsUnit ((e1 u).coeff 0) :=
          isUnit_iff_exists_inv.mpr ⟨v.coeff 1, hc1.symm⟩
        have hunit_e1 : IsUnit (e1 u) := by
          rw [huC]; exact hunit_c.map Polynomial.C
        exact (MulEquiv.isUnit_map e1.toMulEquiv).mp hunit_e1
      rcases (by omega : p.natDegree = 0 ∨ q.natDegree = 0) with hp0 | hq0
      · left
        have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hp0
        rw [hpC] at hpq
        have hc1 := congrArg (fun f => f.coeff 1) hpq
        have hc0 := congrArg (fun f => f.coeff 0) hpq
        simp [Polynomial.coeff_C_mul] at hc1 hc0
        have hu : IsUnit (p.coeff 0) := hcoprime (p.coeff 0) ⟨q.coeff 1, hc1⟩ ⟨q.coeff 0, hc0⟩
        rw [hpC]
        exact hu.map Polynomial.C
      · right
        have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq0
        rw [hqC, mul_comm p (Polynomial.C (q.coeff 0))] at hpq
        have hc1 := congrArg (fun f => f.coeff 1) hpq
        have hc0 := congrArg (fun f => f.coeff 0) hpq
        simp [Polynomial.coeff_C_mul] at hc1 hc0
        have hu : IsUnit (q.coeff 0) := hcoprime (q.coeff 0) ⟨p.coeff 1, hc1⟩ ⟨p.coeff 0, hc0⟩
        rw [hqC]
        exact hu.map Polynomial.C
  · -- Part 2: Substitution injectivity via explicit left inverse
    let g : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 5) K :=
      MvPolynomial.aeval
        (fun i : Fin 2 =>
          match i with
          | 0 => (MvPolynomial.X (0 : Fin 5) : MvPolynomial (Fin 5) K)
          | 1 => MvPolynomial.X 1 * MvPolynomial.X 3 + MvPolynomial.X 2 * MvPolynomial.X 4)
    let leftInv : MvPolynomial (Fin 5) K →ₐ[K] MvPolynomial (Fin 2) K :=
      MvPolynomial.aeval
        (fun j : Fin 5 =>
          match j with
          | 0 => MvPolynomial.X (0 : Fin 2)
          | 1 => MvPolynomial.X (1 : Fin 2)
          | 2 => 0
          | 3 => 1
          | 4 => 0)
    have hcomp : leftInv.comp g = AlgHom.id K (MvPolynomial (Fin 2) K) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [g, leftInv]
    intro x y hxy
    have := congrArg leftInv hxy
    have hx : leftInv (g x) = x := AlgHom.congr_fun hcomp x
    have hy : leftInv (g y) = y := AlgHom.congr_fun hcomp y
    rw [← hx, ← hy]
    exact this
  · -- Part 3: No h-th roots via q-adic valuation (Polynomial.natTrailingDegree in (K[t])[q])
    intro h hh lam hlam b P Q hQ
    let swap2 : MvPolynomial (Fin 2) K ≃+* MvPolynomial (Fin 2) K :=
      (MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 2) 1)).toRingEquiv
    let toPoly : MvPolynomial (Fin 2) K ≃+* Polynomial (MvPolynomial (Fin 1) K) :=
      swap2.trans (MvPolynomial.finSuccEquiv K 1).toRingEquiv
    have htoPoly_q : toPoly (MvPolynomial.X (1 : Fin 2)) = Polynomial.X := by
      simp [toPoly, swap2, MvPolynomial.finSuccEquiv_X_zero]
    have htoPoly_t : toPoly (MvPolynomial.X (0 : Fin 2)) =
        Polynomial.C (MvPolynomial.X (0 : Fin 1)) := by
      have h1 : MvPolynomial.finSuccEquiv K 1 (MvPolynomial.X (1 : Fin 2)) =
          Polynomial.C (MvPolynomial.X (0 : Fin 1)) :=
        MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 1))
      simp [toPoly, swap2, h1]
    have htoPoly_C : ∀ c : K, toPoly (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
      intro c
      have hC : MvPolynomial.finSuccEquiv K 1 (MvPolynomial.C c) =
          Polynomial.C (MvPolynomial.C c) := by
        simpa [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using
          (MvPolynomial.finSuccEquiv K 1).commutes c
      simp [toPoly, swap2, hC]
    have hQ_ne : toPoly Q ≠ 0 := by
      intro h0; exact hQ (toPoly.injective (by rwa [map_zero]))
    have ht_ne : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) K) ≠ 0 :=
      MvPolynomial.X_ne_zero _
    have hlam_ne : (MvPolynomial.C lam : MvPolynomial (Fin 1) K) ≠ 0 :=
      MvPolynomial.C_ne_zero.mpr hlam
    have htd_pow : ∀ (f : Polynomial (MvPolynomial (Fin 1) K)) (n : ℕ), f ≠ 0 →
        (f ^ n).natTrailingDegree = n * f.natTrailingDegree := by
      intro f n hf
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Polynomial.natTrailingDegree_mul (pow_ne_zero k hf) hf, ih]
        ring
    dsimp only
    split_ifs with hb
    · intro heq
      have heq' := congrArg toPoly heq
      simp only [map_mul, map_pow, htoPoly_q, htoPoly_t, htoPoly_C] at heq'
      rw [← Polynomial.C_pow, ← Polynomial.C_mul] at heq'
      have hc_ne : (MvPolynomial.C lam * (MvPolynomial.X (0 : Fin 1)) ^ b.toNat :
          MvPolynomial (Fin 1) K) ≠ 0 :=
        mul_ne_zero hlam_ne (pow_ne_zero _ ht_ne)
      have hP_ne : toPoly P ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by omega)] at heq'
        have hrhs : Polynomial.C (MvPolynomial.C lam * MvPolynomial.X 0 ^ b.toNat) *
            Polynomial.X * (toPoly Q) ^ h ≠ 0 :=
          mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr hc_ne) Polynomial.X_ne_zero)
            (pow_ne_zero _ hQ_ne)
        exact hrhs heq'.symm
      have htd := congrArg Polynomial.natTrailingDegree heq'
      rw [htd_pow _ _ hP_ne,
          Polynomial.natTrailingDegree_mul
            (mul_ne_zero (Polynomial.C_ne_zero.mpr hc_ne) Polynomial.X_ne_zero)
            (pow_ne_zero _ hQ_ne),
          Polynomial.natTrailingDegree_mul (Polynomial.C_ne_zero.mpr hc_ne) Polynomial.X_ne_zero,
          Polynomial.natTrailingDegree_C, Polynomial.natTrailingDegree_X,
          htd_pow _ _ hQ_ne] at htd
      have hmod := congrArg (· % h) htd
      simp [Nat.mul_mod_right, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < h)] at hmod
    · intro heq
      have heq' := congrArg toPoly heq
      simp only [map_mul, map_pow, htoPoly_q, htoPoly_t, htoPoly_C] at heq'
      rw [← Polynomial.C_pow] at heq'
      have htpow_ne : ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) K) ^ (-b).toNat) ≠ 0 :=
        pow_ne_zero _ ht_ne
      have hP_ne : toPoly P ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by omega), zero_mul] at heq'
        have hrhs : Polynomial.C (MvPolynomial.C lam) * Polynomial.X * (toPoly Q) ^ h ≠ 0 :=
          mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr hlam_ne) Polynomial.X_ne_zero)
            (pow_ne_zero _ hQ_ne)
        exact hrhs heq'.symm
      have htd := congrArg Polynomial.natTrailingDegree heq'
      rw [Polynomial.natTrailingDegree_mul (pow_ne_zero _ hP_ne) (Polynomial.C_ne_zero.mpr htpow_ne),
          htd_pow _ _ hP_ne, Polynomial.natTrailingDegree_C,
          Polynomial.natTrailingDegree_mul
            (mul_ne_zero (Polynomial.C_ne_zero.mpr hlam_ne) Polynomial.X_ne_zero)
            (pow_ne_zero _ hQ_ne),
          Polynomial.natTrailingDegree_mul (Polynomial.C_ne_zero.mpr hlam_ne) Polynomial.X_ne_zero,
          Polynomial.natTrailingDegree_C, Polynomial.natTrailingDegree_X,
          htd_pow _ _ hQ_ne] at htd
      have hmod := congrArg (· % h) htd
      simp [Nat.mul_mod_right, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < h)] at hmod

theorem lem_5_1_and_5_2_translation_weights_proved
    (n r h : ℕ) (hrh : r + h ≤ n) (d m : ℕ) (b : ℤ) :
    (h ≤ n - r ∧ n - r ≤ n) ∧
    ((0 ≤ b ∧ b + (d : ℤ) ≤ (m : ℤ) - 1) ↔ (0 ≤ b ∧ (1 : ℤ) + b + (d : ℤ) ≤ (m : ℤ))) := by
  refine ⟨by omega, ?_⟩
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

/-! ### Split Wan Bounds Deduction (`WanBoundsModel` → Exact Threshold & Degree) -/

private lemma wanBounds_eff_iff
    {C : Type*} [Field C] {k : Subfield C} {t q : C} {w : ℕ}
    (W : WanBoundsModel C k t q w) (b : ℤ) :
    W.isEffective (t ^ b * q) ↔ 0 ≤ b := by
  constructor
  · intro heff
    have hlt : W.wanDeg (t ^ b * q) < ⊤ := (W.eff_iff_lt_top _).mp heff
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hlt)
    exact (W.lower_translation b m (le_of_eq hm.symm)).1
  · intro hb
    lift b to ℕ using hb
    have hle := W.upper_realization b
    exact (W.eff_iff_lt_top _).mpr (lt_of_le_of_lt hle (WithTop.coe_lt_top _))

private lemma wanBounds_exact_deg
    {C : Type*} [Field C] {k : Subfield C} {t q : C} {w : ℕ}
    (W : WanBoundsModel C k t q w) (b : ℕ) :
    W.wanDeg (t ^ (b : ℤ) * q) = ((1 + b + 2 * w : ℕ) : WithTop ℕ) := by
  have hup := W.upper_realization b
  have hlt : W.wanDeg (t ^ (b : ℤ) * q) < ⊤ := lt_of_le_of_lt hup (WithTop.coe_lt_top _)
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hlt)
  have hlo := (W.lower_translation (b : ℤ) m (le_of_eq hm.symm)).2
  have hm_ge : 1 + b + 2 * w ≤ m := by omega
  have hge : ((1 + b + 2 * w : ℕ) : WithTop ℕ) ≤ W.wanDeg (t ^ (b : ℤ) * q) := by
    rw [← hm]
    exact WithTop.coe_le_coe.mpr hm_ge
  exact le_antisymm hup hge

theorem thm_5_3_weighted_degree_rings_proved
    {ι : Type*} [Fintype ι] (cost : ι → ℕ)
    (b₁ b₂ : ℕ) (e₁ e₂ : ι → ℕ)
    {C : Type*} [Field C] {k : Subfield C} {t q : C} {w : ℕ}
    (W : WanBoundsModel C k t q w) :
    weightedMonomialCost cost (b₁ + b₂) (e₁ + e₂) =
      weightedMonomialCost cost b₁ e₁ + weightedMonomialCost cost b₂ e₂ ∧
    (∀ b : ℤ, W.isExtended (t ^ b * q)) ∧
    (∀ b : ℤ, W.isEffective (t ^ b * q) ↔ 0 ≤ b) ∧
    (∀ b : ℕ, W.wanDeg (t ^ (b : ℤ) * q) = ((1 + b + 2 * w : ℕ) : WithTop ℕ)) := by
  refine ⟨?_, W.monomial_ext, wanBounds_eff_iff W, wanBounds_exact_deg W⟩
  unfold weightedMonomialCost
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem thm_3_std_L_effectiveness_proved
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
  dsimp only
  let w : ℕ := 2 * inp.κ - 3
  have hκ := inp.hκ_ge
  have hw_pos : 5 ≤ w := by omega
  have ht : inp.t ≠ 0 := inp.ht_ne
  obtain ⟨hcPlusW, hcMinusW, hcrit⟩ := thm_2_darboux_and_std_L_proved inp
  have h_not_eff_top : ∀ z : C, ¬ W.isEffective z → W.wanDeg z = ⊤ := by
    intro z hne
    by_contra hnt
    exact hne ((W.eff_iff_lt_top z).mpr (lt_top_iff_ne_top.mpr hnt))
  have hprop_crit : ∀ (m : ℕ), IsCriticalStdPos inp.κ (m : ℤ) →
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
      ¬ W.isEffective (inp.L_std (1 - (m : ℤ))) := by
    intro m hm
    obtain ⟨_, hLm_q, hLtw_q, _, hLj_q⟩ := hcrit m hm
    refine ⟨(W.ext_of_prop hLm_q).mpr (W.monomial_ext _),
            (W.ext_of_prop hLtw_q).mpr (W.monomial_ext _), ?_, ?_,
            (W.ext_of_prop hLj_q).mpr (W.monomial_ext _), ?_⟩
    · intro hlt
      have hneg : ¬ (0 : ℤ) ≤ 3 * (m : ℤ) - (w : ℤ) := by omega
      have hne1 : ¬ W.isEffective (inp.L_std (m : ℤ)) := by
        rw [W.eff_of_prop hLm_q, wanBounds_eff_iff W]; exact hneg
      have hne2 : ¬ W.isEffective (inp.L_std_tw m) := by
        rw [W.eff_of_prop hLtw_q, wanBounds_eff_iff W]; exact hneg
      exact ⟨hne1, h_not_eff_top _ hne1, hne2, h_not_eff_top _ hne2⟩
    · intro hgt
      have hpos : (0 : ℤ) ≤ 3 * (m : ℤ) - (w : ℤ) := by omega
      have heq_nat : 3 * (m : ℤ) - (w : ℤ) = ((3 * m - w : ℕ) : ℤ) := by omega
      have hdeg_eq : 1 + (3 * m - w) + 2 * w = wanDegreeStd inp.κ m := by
        unfold wanDegreeStd; omega
      have heff1 : W.isEffective (inp.L_std (m : ℤ)) := by
        rw [W.eff_of_prop hLm_q, wanBounds_eff_iff W]; exact hpos
      have hdeg1 : W.wanDeg (inp.L_std (m : ℤ)) = ((wanDegreeStd inp.κ m : ℕ) : WithTop ℕ) := by
        rw [W.deg_of_prop hLm_q, heq_nat, wanBounds_exact_deg W, hdeg_eq]
      have heff2 : W.isEffective (inp.L_std_tw m) := by
        rw [W.eff_of_prop hLtw_q, wanBounds_eff_iff W]; exact hpos
      have hdeg2 : W.wanDeg (inp.L_std_tw m) = ((wanDegreeStd inp.κ m : ℕ) : WithTop ℕ) := by
        rw [W.deg_of_prop hLtw_q, heq_nat, wanBounds_exact_deg W, hdeg_eq]
      exact ⟨heff1, hdeg1, heff2, hdeg2⟩
    · rw [W.eff_of_prop hLj_q, wanBounds_eff_iff W]
      rcases hm with ⟨_, hm2, _⟩
      omega
  have hI_q : AlgProportional k inp.I_norm (inp.t ^ (-((2 * w : ℕ) : ℤ)) * peterssonQuadric inp.P) := by
    have hmul := algProp_mul_left (zpow_ne_zero (-((2 * w : ℕ) : ℤ)) ht) (algProp_symm inp.hq_I)
    have hcancel : inp.t ^ (-((2 * w : ℕ) : ℤ)) * (inp.t ^ (2 * w) * inp.I_norm) = inp.I_norm := by
      rw [← mul_assoc, ← zpow_natCast inp.t (2 * w), ← zpow_add₀ ht, neg_add_cancel, zpow_zero, one_mul]
    rwa [hcancel] at hmul
  have hN_q : AlgProportional k inp.N_norm (inp.t ^ (-((2 * w + 3 : ℕ) : ℤ)) * peterssonQuadric inp.P) := by
    have hqN := (prop_4_1_petersson_quadric_proved inp).2.2.2
    have hmul := algProp_mul_left (zpow_ne_zero (-((2 * w + 3 : ℕ) : ℤ)) ht) (algProp_symm hqN)
    have hcancel : inp.t ^ (-((2 * w + 3 : ℕ) : ℤ)) * (inp.t ^ (2 * w + 3) * inp.N_norm) = inp.N_norm := by
      rw [← mul_assoc, ← zpow_natCast inp.t (2 * w + 3), ← zpow_add₀ ht, neg_add_cancel, zpow_zero, one_mul]
    rwa [hcancel] at hmul
  have hq_zero : inp.t ^ ((0 : ℕ) : ℤ) * peterssonQuadric inp.P = peterssonQuadric inp.P := by
    simp
  refine ⟨?_, hprop_crit, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro m ⟨r, hr⟩; omega
  · exact ⟨(W.ext_of_prop hI_q).mpr (W.monomial_ext _),
           by rw [W.eff_of_prop hI_q, wanBounds_eff_iff W]; omega⟩
  · exact ⟨(W.ext_of_prop hN_q).mpr (W.monomial_ext _),
           by rw [W.eff_of_prop hN_q, wanBounds_eff_iff W]; omega⟩
  · exact ⟨(W.ext_of_prop hcPlusW).mpr (W.monomial_ext _),
           by rw [W.eff_of_prop hcPlusW, wanBounds_eff_iff W]; omega⟩
  · exact ⟨(W.ext_of_prop hcMinusW).mpr (W.monomial_ext _),
           by rw [W.eff_of_prop hcMinusW, wanBounds_eff_iff W]; omega⟩
  · constructor
    · have h0 := (wanBounds_eff_iff W 0).mpr le_rfl
      simpa using h0
    · have hd := wanBounds_exact_deg W 0
      have hd' : W.wanDeg (peterssonQuadric inp.P) = ((1 + 0 + 2 * w : ℕ) : WithTop ℕ) := by
        simpa using hd
      rw [hd']
      congr 1; omega
  · intro hκ20
    have hw37 : w = 37 := by omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ((hprop_crit 2 ⟨⟨1, by omega⟩, by omega, by omega⟩).2.2.1 (by omega)).1
      · exact ((hprop_crit 4 ⟨⟨2, by omega⟩, by omega, by omega⟩).2.2.1 (by omega)).1
      · exact ((hprop_crit 6 ⟨⟨3, by omega⟩, by omega, by omega⟩).2.2.1 (by omega)).1
      · exact ((hprop_crit 8 ⟨⟨4, by omega⟩, by omega, by omega⟩).2.2.1 (by omega)).1
      · exact ((hprop_crit 10 ⟨⟨5, by omega⟩, by omega, by omega⟩).2.2.1 (by omega)).1
      · exact ((hprop_crit 12 ⟨⟨6, by omega⟩, by omega, by omega⟩).2.2.1 (by omega)).1
    · have h14 := (hprop_crit 14 ⟨⟨7, by omega⟩, by omega, by omega⟩).2.2.2.1 (by omega)
      exact ⟨h14.1, by simpa [wanDegreeStd, hκ20] using h14.2.1⟩
    · have h16 := (hprop_crit 16 ⟨⟨8, by omega⟩, by omega, by omega⟩).2.2.2.1 (by omega)
      exact ⟨h16.1, by simpa [wanDegreeStd, hκ20] using h16.2.1⟩
    · have h18 := (hprop_crit 18 ⟨⟨9, by omega⟩, by omega, by omega⟩).2.2.2.1 (by omega)
      exact ⟨h18.1, by simpa [wanDegreeStd, hκ20] using h18.2.1⟩

end SiegelHilbert118
end
end
