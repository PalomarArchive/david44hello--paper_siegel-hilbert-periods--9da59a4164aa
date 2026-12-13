/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import SiegelHilbert118TauCeti.Defs.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Order.Prod.Lex.Basic

/-! # Lane B Proofs (Part 2): Algebraic Independence, No-$h$-th-Root Theorem, Weighted Polynomial Degree, Yoshida $\mathbb{F}_2$-Affine Basis Transfer, and Transcendence-Basis Tower Law

Proves the five declarations assigned to `TauCetiFieldTrdeg.lean`:
- `tauceti_alg_indep_scaling_and_tate_shift_proved` (P2.11: algebraic independence preserved
  under nonzero base-field scaling and integer powers of `t`);
- `tauceti_fraction_field_no_hth_root_proved` (P2.12: no $h$-th root in
  `FractionRing (MvPolynomial (Fin 2) K)` and transfer to `IntermediateField.adjoin K {t, q}`
  given `AlgebraicIndependent K ![t, q]`);
- `tauceti_general_polynomial_wan_degree_proved` (P2.13: unconditional multiplicativity of
  `weightedPolyDeg` and exact Wan degree equality given split upper/lower bounds);
- `tauceti_yoshida_affine_basis_field_indep_proved` (P2.14: Yoshida signed product membership
  in `IntermediateField.adjoin K (Set.range gen)`, odd-determinant power relation for every
  $\mathbb{F}_2$-affine basis, and independence transfer given `AlgebraicIndependent K gen`,
  nonvacuous for `d > 0`);
- `tauceti_intermediate_field_tower_law_proved` (P2.16: `IntermediateField` transcendence-basis
  tower law `a + b = c` for three finite transcendence bases plus numerical dimension squeeze). -/

@[expose] public section
noncomputable section

namespace SiegelHilbert118TauCeti

open Matrix Finset
open scoped Pointwise Cardinal

/-! ### Shared Power Helpers -/

private lemma zpow_sum_eq_prod {C : Type*} [Field C] {a : C} (ha : a ≠ 0)
    {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx, zpow_add₀ ha, ih]

private lemma prod_zpow_eq {C : Type*} [Field C]
    {α : Type*} [DecidableEq α] (s : Finset α) (f : α → C) (d : ℤ) :
    (∏ i ∈ s, f i) ^ d = ∏ i ∈ s, (f i) ^ d := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, mul_zpow, ih]

/-! ### P2.11: Field-Level Algebraic Independence under Scaling and Tate-Power Shifts -/

/-- Proof of Theorem P2.11 (algebraic independence preserved under nonzero base-field scaling
and arbitrary integer Tate-power shifts). -/
theorem tauceti_alg_indep_scaling_and_tate_shift_proved
    {K C ι : Type*} [Field K] [Field C] [Algebra K C]
    (t : C) (y : ι → C)
    (hind : AlgebraicIndependent K (Option.elim' t y))
    (lam : ι → K) (hlam : ∀ i, lam i ≠ 0) (e : ι → ℤ) :
    AlgebraicIndependent K
      (Option.elim' t (fun i => algebraMap K C (lam i) * t ^ (e i) * y i)) := by
  classical
  have ht : t ≠ 0 := by
    intro ht0
    have hX : (MvPolynomial.X none : MvPolynomial (Option ι) K) ≠ 0 := MvPolynomial.X_ne_zero none
    have heval : MvPolynomial.aeval (Option.elim' t y)
        (MvPolynomial.X none : MvPolynomial (Option ι) K) = 0 := by
      simp [ht0]
    exact hX (algebraicIndependent_iff.mp hind _ heval)
  let z : Option ι → C := Option.elim' t (fun i => algebraMap K C (lam i) * t ^ (e i) * y i)
  rw [algebraicIndependent_iff]
  intro P hP
  let negShift : ι → ℕ := fun i => (-e i).toNat
  have hnegShift : ∀ i : ι, (0 : ℤ) ≤ (negShift i : ℤ) + e i := by
    intro i
    dsimp [negShift]
    omega
  let need : (Option ι →₀ ℕ) → ℕ :=
    fun m => m.sum (fun v k => match v with | none => 0 | some i => k * negShift i)
  let N : ℕ := P.support.sup need
  let eSum : (Option ι →₀ ℕ) → ℤ :=
    fun m => m.sum (fun v k => match v with | none => 0 | some i => (k : ℤ) * e i)
  let tExp : (Option ι →₀ ℕ) → ℤ := fun m => (N : ℤ) + (m none : ℤ) + eSum m
  have htExp_nonneg : ∀ m ∈ P.support, (0 : ℤ) ≤ tExp m := by
    intro m hm
    have hle : need m ≤ N := Finset.le_sup (f := need) hm
    have hsum_nn : (0 : ℤ) ≤ (need m : ℤ) + eSum m := by
      dsimp [need, eSum]
      rw [Finsupp.sum, Finsupp.sum, Nat.cast_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_nonneg fun v _ => ?_
      cases v with
      | none => simp
      | some i =>
        simp only [Nat.cast_mul]
        have hi := hnegShift i
        nlinarith
    dsimp [tExp]
    linarith
  let shiftMono : (Option ι →₀ ℕ) → (Option ι →₀ ℕ) :=
    fun m => m.update none (tExp m).toNat
  have hshift_inj : Set.InjOn shiftMono P.support := by
    intro m₁ hm₁ m₂ hm₂ hEq
    have hsome : ∀ i : ι, m₁ (some i) = m₂ (some i) := by
      intro i
      have hi := congrFun (congrArg DFunLike.coe hEq) (some i)
      simpa [shiftMono, Finsupp.update_apply] using hi
    have heSum_eq : eSum m₁ = eSum m₂ := by
      dsimp [eSum]
      have hsub : ∀ (m : Option ι →₀ ℕ) (S : Finset (Option ι)), m.support ⊆ S →
          m.sum (fun v k => match v with | none => 0 | some i => (k : ℤ) * e i) =
          ∑ v ∈ S, match v with | none => 0 | some i => (m v : ℤ) * e i := by
        intro m S hS
        rw [Finsupp.sum]
        refine Finset.sum_subset hS fun v _ hv => ?_
        have h0 : m v = 0 := Finsupp.notMem_support_iff.mp hv
        cases v <;> simp [h0]
      rw [hsub m₁ (m₁.support ∪ m₂.support) Finset.subset_union_left,
          hsub m₂ (m₁.support ∪ m₂.support) Finset.subset_union_right]
      refine Finset.sum_congr rfl fun v _ => ?_
      cases v with
      | none => rfl
      | some i => rw [hsome i]
    have hnone_toNat : (tExp m₁).toNat = (tExp m₂).toNat := by
      have h0 := congrFun (congrArg DFunLike.coe hEq) none
      simpa [shiftMono, Finsupp.update_apply] using h0
    have htExp_eq : tExp m₁ = tExp m₂ := by
      have h1 := htExp_nonneg m₁ hm₁
      have h2 := htExp_nonneg m₂ hm₂
      omega
    have hnone_eq : m₁ none = m₂ none := by
      dsimp [tExp] at htExp_eq
      omega
    ext v
    cases v with
    | none => exact hnone_eq
    | some i => exact hsome i
  let lamProd : (Option ι →₀ ℕ) → K :=
    fun m => m.prod (fun v k => match v with | none => 1 | some i => (lam i) ^ k)
  let Q : MvPolynomial (Option ι) K :=
    ∑ m ∈ P.support, MvPolynomial.monomial (shiftMono m) (P.coeff m * lamProd m)
  have hQ_eval : MvPolynomial.aeval (Option.elim' t y) Q = t ^ N * MvPolynomial.aeval z P := by
    have hPz : MvPolynomial.aeval z P =
        ∑ m ∈ P.support, algebraMap K C (P.coeff m) * m.prod (fun v k => z v ^ k) := by
      conv_lhs => rw [P.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [MvPolynomial.aeval_monomial]
    rw [hPz, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [MvPolynomial.aeval_monomial, map_mul]
    have hprod_shift :
        (shiftMono m).prod (fun v k => (Option.elim' t y v) ^ k) =
        t ^ (tExp m).toNat * m.prod (fun v k => match v with | none => 1 | some i => y i ^ k) := by
      have hsplit : ∀ (d : Option ι →₀ ℕ) (S : Finset (Option ι)), d.support ⊆ S → none ∈ S →
          d.prod (fun v k => (Option.elim' t y v) ^ k) =
          t ^ (d none) * ∏ v ∈ S, match v with | none => 1 | some i => y i ^ (d v) := by
        intro d S hS hnoneS
        rw [Finsupp.prod]
        have h1 : ∏ v ∈ d.support, (Option.elim' t y v) ^ d v =
            ∏ v ∈ S, (Option.elim' t y v) ^ d v := by
          refine Finset.prod_subset hS fun v _ hv => ?_
          simp [Finsupp.notMem_support_iff.mp hv]
        have h2 : (∏ v ∈ S, match v with | none => (1 : C) | some i => y i ^ (d v)) =
            ∏ v ∈ S.erase none, match v with | none => (1 : C) | some i => y i ^ (d v) := by
          rw [← Finset.mul_prod_erase S _ hnoneS]
          simp
        rw [h1, ← Finset.mul_prod_erase S _ hnoneS, h2]
        simp only [Option.elim'_none]
        congr 1
        refine Finset.prod_congr rfl fun v hv => ?_
        have hvne : v ≠ none := (Finset.mem_erase.mp hv).1
        cases v with
        | none => exact absurd rfl hvne
        | some i => rfl
      have hS_sub1 : (shiftMono m).support ⊆ insert none m.support := by
        intro v hv
        rcases eq_or_ne v none with rfl | hvne
        · exact Finset.mem_insert_self none _
        · refine Finset.mem_insert_of_mem ?_
          rw [Finsupp.mem_support_iff] at hv ⊢
          simpa [shiftMono, Finsupp.update_apply, hvne] using hv
      rw [hsplit (shiftMono m) (insert none m.support) hS_sub1 (Finset.mem_insert_self _ _)]
      have hnone_val : (shiftMono m) none = (tExp m).toNat := by simp [shiftMono]
      rw [hnone_val]
      congr 1
      rw [Finsupp.prod]
      trans (∏ v ∈ insert none m.support, match v with | none => (1 : C) | some i => y i ^ m v)
      · refine Finset.prod_congr rfl fun v _ => ?_
        cases v with
        | none => rfl
        | some i => simp [shiftMono, Finsupp.update_apply]
      · symm
        refine Finset.prod_subset (Finset.subset_insert none m.support) fun v _ hv => ?_
        cases v with
        | none => rfl
        | some i => simp [Finsupp.notMem_support_iff.mp hv]
    have ht_zpow : t ^ (tExp m).toNat =
        t ^ N * t ^ (m none) * m.prod (fun v k => match v with | none => 1 | some i => (t ^ e i) ^ k) := by
      have hnn := htExp_nonneg m hm
      rw [← zpow_natCast t (tExp m).toNat, Int.toNat_of_nonneg hnn]
      dsimp [tExp]
      rw [zpow_add₀ ht, zpow_add₀ ht, zpow_natCast, zpow_natCast]
      congr 1
      dsimp [eSum]
      rw [Finsupp.sum, Finsupp.prod, zpow_sum_eq_prod ht]
      refine Finset.prod_congr rfl fun v _ => ?_
      cases v with
      | none => simp
      | some i =>
        dsimp only
        rw [mul_comm, zpow_mul, zpow_natCast]
    have hlam_map : algebraMap K C (lamProd m) =
        m.prod (fun v k => match v with | none => 1 | some i => algebraMap K C (lam i) ^ k) := by
      dsimp [lamProd]
      rw [Finsupp.prod, Finsupp.prod, map_prod]
      refine Finset.prod_congr rfl fun v _ => ?_
      cases v with
      | none => simp
      | some i => simp
    have hm_prod_z :
        m.prod (fun v k => z v ^ k) =
        t ^ (m none) *
          (m.prod (fun v k => match v with | none => 1 | some i => algebraMap K C (lam i) ^ k) *
           m.prod (fun v k => match v with | none => 1 | some i => (t ^ e i) ^ k) *
           m.prod (fun v k => match v with | none => 1 | some i => y i ^ k)) := by
      have hsplit_z : m.prod (fun v k => z v ^ k) =
          t ^ (m none) * ∏ v ∈ insert none m.support,
            match v with | none => 1 | some i => (algebraMap K C (lam i) * t ^ e i * y i) ^ (m v) := by
        rw [Finsupp.prod]
        have h1 : ∏ v ∈ m.support, z v ^ m v = ∏ v ∈ insert none m.support, z v ^ m v := by
          refine Finset.prod_subset (Finset.subset_insert none _) fun v _ hv => ?_
          simp [Finsupp.notMem_support_iff.mp hv]
        have h2 : (∏ v ∈ insert none m.support,
            match v with | none => (1 : C) | some i => (algebraMap K C (lam i) * t ^ e i * y i) ^ (m v)) =
            ∏ v ∈ (insert none m.support).erase none,
            match v with | none => (1 : C) | some i => (algebraMap K C (lam i) * t ^ e i * y i) ^ (m v) := by
          rw [← Finset.mul_prod_erase (insert none m.support) _ (Finset.mem_insert_self _ _)]
          simp
        rw [h1, ← Finset.mul_prod_erase (insert none m.support) _ (Finset.mem_insert_self _ _), h2]
        simp only [z, Option.elim'_none]
        congr 1
        refine Finset.prod_congr rfl fun v hv => ?_
        have hvne : v ≠ none := (Finset.mem_erase.mp hv).1
        cases v with
        | none => exact absurd rfl hvne
        | some i => rfl
      rw [hsplit_z]
      congr 1
      rw [Finsupp.prod, Finsupp.prod, Finsupp.prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      symm
      trans (∏ v ∈ m.support,
        match v with | none => (1 : C) | some i => (algebraMap K C (lam i) * t ^ e i * y i) ^ m v)
      · refine Finset.prod_congr rfl fun v _ => ?_
        cases v with
        | none => simp
        | some i =>
          dsimp only
          rw [mul_pow, mul_pow]
      · refine Finset.prod_subset (Finset.subset_insert none _) fun v _ hv => ?_
        cases v with
        | none => rfl
        | some i => simp [Finsupp.notMem_support_iff.mp hv]
    rw [hprod_shift, ht_zpow, hlam_map, hm_prod_z]
    ring
  have hQ_zero : Q = 0 := algebraicIndependent_iff.mp hind Q (by rw [hQ_eval, hP, mul_zero])
  by_contra hP_nz
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hP_nz
  have hcoeff0 : Q.coeff (shiftMono m₀) = 0 := by simp [hQ_zero]
  have hcoeffQ : Q.coeff (shiftMono m₀) = P.coeff m₀ * lamProd m₀ := by
    dsimp [Q]
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single m₀]
    · simp [MvPolynomial.coeff_monomial]
    · intro m hm hne
      rw [MvPolynomial.coeff_monomial]
      split_ifs with hEq
      · exact absurd (hshift_inj hm hm₀ hEq) hne
      · rfl
    · intro hnotmem
      exact absurd hm₀ hnotmem
  have hprod_nz : lamProd m₀ ≠ 0 := by
    dsimp [lamProd]
    rw [Finsupp.prod]
    refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
    cases v with
    | none => exact one_ne_zero
    | some i => exact pow_ne_zero _ (hlam i)
  have hP0 : P.coeff m₀ = 0 := by
    have hmul : P.coeff m₀ * lamProd m₀ = 0 := hcoeffQ.symm.trans hcoeff0
    exact (mul_eq_zero.mp hmul).resolve_right hprod_nz
  exact MvPolynomial.mem_support_iff.mp hm₀ hP0

/-! ### P2.12: Actual Fraction-Field & Subfield No-$h$-th-Root Theorem -/

private lemma mvPoly_no_hth_root_eq {K : Type*} [Field K]
    (h : ℕ) (hh : 2 ≤ h) (lam : K) (hlam : lam ≠ 0) (k : ℕ)
    (p q : MvPolynomial (Fin 2) K) (hq : q ≠ 0) :
    (p ^ h ≠ MvPolynomial.C lam * MvPolynomial.X 0 ^ k * MvPolynomial.X 1 * q ^ h) ∧
    (MvPolynomial.X 0 ^ k * p ^ h ≠ MvPolynomial.C lam * MvPolynomial.X 1 * q ^ h) := by
  let φ : MvPolynomial (Fin 2) K ≃ₐ[K] Polynomial (MvPolynomial (Fin 1) K) :=
    (MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 2) 1)).trans (MvPolynomial.finSuccEquiv K 1)
  have hφC : φ (MvPolynomial.C lam) = Polynomial.C (MvPolynomial.C lam) := by
    change φ (algebraMap K (MvPolynomial (Fin 2) K) lam) = Polynomial.C (MvPolynomial.C lam)
    rw [AlgEquiv.commutes]
    rfl
  have hφX0 : φ (MvPolynomial.X 0) = Polynomial.C (MvPolynomial.X 0) := by
    have h1 : (MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 2) 1)) (MvPolynomial.X 0) =
        MvPolynomial.X (Fin.succ 0) := by
      simp [Equiv.swap_apply_left]
    change (MvPolynomial.finSuccEquiv K 1)
        ((MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 2) 1)) (MvPolynomial.X 0)) =
      Polynomial.C (MvPolynomial.X 0)
    rw [h1, MvPolynomial.finSuccEquiv_X_succ]
  have hφX1 : φ (MvPolynomial.X 1) = Polynomial.X := by
    simp [φ, Equiv.swap_apply_right, MvPolynomial.finSuccEquiv_X_zero]
  have hφq_nz : φ q ≠ 0 := fun h0 => hq (φ.injective (by simpa using h0))
  have hC_nz : (MvPolynomial.C lam : MvPolynomial (Fin 1) K) ≠ 0 := by
    simpa using hlam
  have hX0_nz : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) K) ≠ 0 :=
    MvPolynomial.X_ne_zero 0
  have hφX0k_nz : (Polynomial.C (MvPolynomial.X (0 : Fin 1)) : Polynomial (MvPolynomial (Fin 1) K)) ^ k ≠ 0 :=
    pow_ne_zero k (Polynomial.C_ne_zero.mpr hX0_nz)
  have hφC_nz : (Polynomial.C (MvPolynomial.C lam) : Polynomial (MvPolynomial (Fin 1) K)) ≠ 0 :=
    Polynomial.C_ne_zero.mpr hC_nz
  constructor
  · intro heq
    have hφ := congrArg φ heq
    simp only [map_mul, map_pow, hφC, hφX0, hφX1] at hφ
    have hdeg := congrArg Polynomial.natDegree hφ
    rw [Polynomial.natDegree_pow,
        Polynomial.natDegree_mul (mul_ne_zero (mul_ne_zero hφC_nz hφX0k_nz) Polynomial.X_ne_zero) (pow_ne_zero h hφq_nz),
        Polynomial.natDegree_mul (mul_ne_zero hφC_nz hφX0k_nz) Polynomial.X_ne_zero,
        Polynomial.natDegree_mul hφC_nz hφX0k_nz,
        Polynomial.natDegree_pow, Polynomial.natDegree_pow,
        Polynomial.natDegree_C, Polynomial.natDegree_C, Polynomial.natDegree_X] at hdeg
    simp only [mul_zero, zero_add] at hdeg
    have hle_deg : (φ q).natDegree ≤ (φ p).natDegree := by nlinarith
    have hdvd : h ∣ 1 := by
      refine ⟨(φ p).natDegree - (φ q).natDegree, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    have hle := Nat.le_of_dvd Nat.one_pos hdvd
    omega
  · intro heq
    have hφ := congrArg φ heq
    simp only [map_mul, map_pow, hφC, hφX0, hφX1] at hφ
    have hrhs_nz : Polynomial.C (MvPolynomial.C lam) * Polynomial.X * φ q ^ h ≠ 0 :=
      mul_ne_zero (mul_ne_zero hφC_nz Polynomial.X_ne_zero) (pow_ne_zero h hφq_nz)
    have hφph_nz : φ p ^ h ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hφ
      exact hrhs_nz hφ.symm
    have hdeg := congrArg Polynomial.natDegree hφ
    rw [Polynomial.natDegree_mul hφX0k_nz hφph_nz,
        Polynomial.natDegree_mul (mul_ne_zero hφC_nz Polynomial.X_ne_zero) (pow_ne_zero h hφq_nz),
        Polynomial.natDegree_mul hφC_nz Polynomial.X_ne_zero,
        Polynomial.natDegree_pow, Polynomial.natDegree_pow, Polynomial.natDegree_pow,
        Polynomial.natDegree_C, Polynomial.natDegree_C, Polynomial.natDegree_X] at hdeg
    simp only [mul_zero, zero_add] at hdeg
    have hle_deg : (φ q).natDegree ≤ (φ p).natDegree := by nlinarith
    have hdvd : h ∣ 1 := by
      refine ⟨(φ p).natDegree - (φ q).natDegree, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    have hle := Nat.le_of_dvd Nat.one_pos hdvd
    omega

private lemma fracRing_no_hth_root {K : Type*} [Field K]
    (h : ℕ) (hh : 2 ≤ h) (lam : K) (hlam : lam ≠ 0) (b : ℤ)
    (x : FractionRing (MvPolynomial (Fin 2) K)) :
    let ιF := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
    x ^ h ≠ ιF (MvPolynomial.C lam) * (ιF (MvPolynomial.X 0)) ^ b * ιF (MvPolynomial.X 1) := by
  intro ιF hx
  obtain ⟨⟨p, ⟨q, hq_mem⟩⟩, hxq⟩ :=
    IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial (Fin 2) K)) x
  dsimp only at hxq
  have hq : q ≠ 0 := nonZeroDivisors.ne_zero hq_mem
  have hιq : ιF q * x = ιF p := by
    rw [← hxq]
    exact IsLocalization.mk'_spec' (FractionRing (MvPolynomial (Fin 2) K)) p ⟨q, hq_mem⟩
  have hmul : (ιF p) ^ h = ιF (MvPolynomial.C lam) * (ιF (MvPolynomial.X 0)) ^ b *
      ιF (MvPolynomial.X 1) * (ιF q) ^ h := by
    rw [← hιq, mul_pow, hx]
    ring
  have hX0_nz : ιF (MvPolynomial.X 0) ≠ 0 := by
    intro h0
    exact MvPolynomial.X_ne_zero (0 : Fin 2) (IsFractionRing.injective (MvPolynomial (Fin 2) K)
      (FractionRing (MvPolynomial (Fin 2) K)) (by rw [map_zero]; exact h0))
  cases b with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast] at hmul
    have hEq : ιF (p ^ h) = ιF (MvPolynomial.C lam * MvPolynomial.X 0 ^ k *
        MvPolynomial.X 1 * q ^ h) := by
      simpa only [map_mul, map_pow] using hmul
    have hpoly := IsFractionRing.injective (MvPolynomial (Fin 2) K)
      (FractionRing (MvPolynomial (Fin 2) K)) hEq
    exact (mvPoly_no_hth_root_eq h hh lam hlam k p q hq).1 hpoly
  | negSucc k =>
    rw [zpow_negSucc] at hmul
    have hmul2 : (ιF (MvPolynomial.X 0)) ^ (k + 1) * (ιF p) ^ h =
        ιF (MvPolynomial.C lam) * ιF (MvPolynomial.X 1) * (ιF q) ^ h := by
      calc (ιF (MvPolynomial.X 0)) ^ (k + 1) * (ιF p) ^ h
          = (ιF (MvPolynomial.X 0)) ^ (k + 1) *
              (ιF (MvPolynomial.C lam) * ((ιF (MvPolynomial.X 0)) ^ (k + 1))⁻¹ *
                ιF (MvPolynomial.X 1) * (ιF q) ^ h) := by rw [hmul]
        _ = ιF (MvPolynomial.C lam) *
              ((ιF (MvPolynomial.X 0)) ^ (k + 1) * ((ιF (MvPolynomial.X 0)) ^ (k + 1))⁻¹) *
              ιF (MvPolynomial.X 1) * (ιF q) ^ h := by ring
        _ = ιF (MvPolynomial.C lam) * ιF (MvPolynomial.X 1) * (ιF q) ^ h := by
              rw [mul_inv_cancel₀ (pow_ne_zero (k + 1) hX0_nz), mul_one]
    have hEq : ιF (MvPolynomial.X 0 ^ (k + 1) * p ^ h) =
        ιF (MvPolynomial.C lam * MvPolynomial.X 1 * q ^ h) := by
      simpa only [map_mul, map_pow] using hmul2
    have hpoly := IsFractionRing.injective (MvPolynomial (Fin 2) K)
      (FractionRing (MvPolynomial (Fin 2) K)) hEq
    exact (mvPoly_no_hth_root_eq h hh lam hlam (k + 1) p q hq).2 hpoly

/-- Proof of Theorem P2.12 (fraction-field and `IntermediateField.adjoin K {t, q}` no-$h$-th-root
theorem for `h ≥ 2`). -/
theorem tauceti_fraction_field_no_hth_root_proved
    {K C : Type*} [Field K] [Field C] [Algebra K C]
    (h : ℕ) (hh : 2 ≤ h) (lam : K) (hlam : lam ≠ 0) (b : ℤ) :
    (∀ x : FractionRing (MvPolynomial (Fin 2) K),
      let ιF := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
      x ^ h ≠ ιF (MvPolynomial.C lam) * (ιF (MvPolynomial.X 0)) ^ b * ιF (MvPolynomial.X 1)) ∧
    (∀ (t q : C), AlgebraicIndependent K (![t, q] : Fin 2 → C) →
      ∀ x ∈ IntermediateField.adjoin K ({t, q} : Set C),
        x ^ h ≠ algebraMap K C lam * t ^ b * q) := by
  refine ⟨fracRing_no_hth_root h hh lam hlam b, ?_⟩
  intro t q hind x hx hxh
  let ψ : MvPolynomial (Fin 2) K →ₐ[K] C := MvPolynomial.aeval ![t, q]
  have hψ_inj : Function.Injective ψ := algebraicIndependent_iff_injective_aeval.mp hind
  let Ψ : FractionRing (MvPolynomial (Fin 2) K) →ₐ[K] C :=
    IsFractionRing.liftAlgHom (g := ψ) hψ_inj
  let ιF := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  have hΨ_comp : ∀ p : MvPolynomial (Fin 2) K, Ψ (ιF p) = ψ p := by
    intro p
    change IsFractionRing.lift hψ_inj (ιF p) = ψ p
    exact IsFractionRing.lift_algebraMap hψ_inj p
  have hle : IntermediateField.adjoin K ({t, q} : Set C) ≤ Ψ.fieldRange := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro c (rfl | rfl)
    · refine ⟨ιF (MvPolynomial.X 0), ?_⟩
      change Ψ (ιF (MvPolynomial.X 0)) = c
      rw [hΨ_comp]; simp [ψ]
    · refine ⟨ιF (MvPolynomial.X 1), ?_⟩
      change Ψ (ιF (MvPolynomial.X 1)) = c
      rw [hΨ_comp]; simp [ψ]
  obtain ⟨y, hy⟩ := hle hx
  have hy' : Ψ y = x := hy
  have hΨ_inj : Function.Injective Ψ := Ψ.toRingHom.injective
  apply fracRing_no_hth_root h hh lam hlam b y
  apply hΨ_inj
  rw [map_pow, hy', hxh, map_mul, map_mul, map_zpow₀, hΨ_comp, hΨ_comp, hΨ_comp]
  simp [ψ]

/-! ### P2.13: General Multi-Variable Polynomial Weighted Degree & Exact Wan Degree -/

private def monoWeight {ι : Type*} [Fintype ι] (cost : ι → ℕ) (m : Option ι →₀ ℕ) : ℕ :=
  m none + ∑ i : ι, m (some i) * cost i

private lemma monoWeight_add {ι : Type*} [Fintype ι] (cost : ι → ℕ)
    (m₁ m₂ : Option ι →₀ ℕ) :
    monoWeight cost (m₁ + m₂) = monoWeight cost m₁ + monoWeight cost m₂ := by
  simp only [monoWeight, Finsupp.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

private lemma finLex_add_eq_iff {n : ℕ} {u₁ u₂ v₁ v₂ : Lex (Fin n → ℕ)}
    (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂)
    (heq : toLex (ofLex u₁ + ofLex v₁) = toLex (ofLex u₂ + ofLex v₂)) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have heq_fn : ∀ k : Fin n, ofLex u₁ k + ofLex v₁ k = ofLex u₂ k + ofLex v₂ k := by
    intro k
    have hk := congrFun (congrArg ofLex heq) k
    simpa only [ofLex_toLex, Pi.add_apply] using hk
  have hnotlt : ¬ (u₁ < u₂) := by
    intro hult
    rcases eq_or_lt_of_le hv with rfl | hvlt
    · rcases hult with ⟨k, _, hlt⟩
      have hk := heq_fn k
      change ofLex u₁ k < ofLex u₂ k at hlt
      omega
    · rcases hult with ⟨k₁, hpre₁, hlt₁⟩
      rcases hvlt with ⟨k₂, hpre₂, hlt₂⟩
      change ofLex u₁ k₁ < ofLex u₂ k₁ at hlt₁
      change ofLex v₁ k₂ < ofLex v₂ k₂ at hlt₂
      rcases lt_trichotomy k₁ k₂ with h12 | rfl | h21
      · have hk := heq_fn k₁
        have h2 : ofLex v₁ k₁ = ofLex v₂ k₁ := hpre₂ k₁ h12
        omega
      · have hk := heq_fn k₁
        omega
      · have hk := heq_fn k₂
        have h1 : ofLex u₁ k₂ = ofLex u₂ k₂ := hpre₁ k₂ h21
        omega
  have hu_eq : u₁ = u₂ := le_antisymm hu (not_lt.mp hnotlt)
  subst hu_eq
  refine ⟨rfl, ?_⟩
  apply ofLex.injective
  funext k
  have hk := heq_fn k
  omega

private lemma weightedPolyDeg_mul_proved {ι K : Type*} [Fintype ι] [Field K]
    (cost : ι → ℕ) (f g : MvPolynomial (Option ι) K) (hf : f ≠ 0) (hg : g ≠ 0) :
    weightedPolyDeg cost (f * g) = weightedPolyDeg cost f + weightedPolyDeg cost g := by
  classical
  change (f * g).support.sup (monoWeight cost) =
    f.support.sup (monoWeight cost) + g.support.sup (monoWeight cost)
  apply le_antisymm
  · refine Finset.sup_le fun m hm => ?_
    have hmem : m ∈ f.support + g.support := MvPolynomial.support_mul f g hm
    rcases Finset.mem_add.mp hmem with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
    rw [monoWeight_add]
    exact Nat.add_le_add (Finset.le_sup (f := monoWeight cost) hm₁)
      (Finset.le_sup (f := monoWeight cost) hm₂)
  · let e := Fintype.equivFin (Option ι)
    let key : (Option ι →₀ ℕ) → ℕ ×ₗ Lex (Fin (Fintype.card (Option ι)) → ℕ) :=
      fun m => toLex (monoWeight cost m, toLex (fun k => m (e.symm k)))
    have hkey_fst_le : ∀ {m₁ m₂}, key m₁ ≤ key m₂ → monoWeight cost m₁ ≤ monoWeight cost m₂ := by
      intro m₁ m₂ h
      rw [Prod.Lex.le_iff] at h
      rcases h with hlt | ⟨heq, _⟩
      · exact le_of_lt hlt
      · exact le_of_eq heq
    have hkey_inj : Function.Injective key := by
      intro m₁ m₂ h
      have hsnd : toLex (fun k => m₁ (e.symm k)) = toLex (fun k => m₂ (e.symm k)) :=
        congrArg (Prod.snd ∘ ofLex) h
      ext x
      have hx := congrFun (congrArg ofLex hsnd) (e x)
      simpa using hx
    have hfs : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
    have hgs : g.support.Nonempty := MvPolynomial.support_nonempty.mpr hg
    obtain ⟨m_f, hmf_mem, hmf_max⟩ := Finset.exists_max_image f.support key hfs
    obtain ⟨m_g, hmg_mem, hmg_max⟩ := Finset.exists_max_image g.support key hgs
    have hwf : f.support.sup (monoWeight cost) = monoWeight cost m_f := by
      apply le_antisymm
      · exact Finset.sup_le fun m hm => hkey_fst_le (hmf_max m hm)
      · exact Finset.le_sup (f := monoWeight cost) hmf_mem
    have hwg : g.support.sup (monoWeight cost) = monoWeight cost m_g := by
      apply le_antisymm
      · exact Finset.sup_le fun m hm => hkey_fst_le (hmg_max m hm)
      · exact Finset.le_sup (f := monoWeight cost) hmg_mem
    have hcoeff : (f * g).coeff (m_f + m_g) = f.coeff m_f * g.coeff m_g := by
      rw [MvPolynomial.coeff_mul]
      rw [Finset.sum_eq_single (m_f, m_g)]
      · intro p hp hpne
        by_contra hnz
        have hp1_nz : f.coeff p.1 ≠ 0 := left_ne_zero_of_mul hnz
        have hp2_nz : g.coeff p.2 ≠ 0 := right_ne_zero_of_mul hnz
        have hp1_mem : p.1 ∈ f.support := MvPolynomial.mem_support_iff.mpr hp1_nz
        have hp2_mem : p.2 ∈ g.support := MvPolynomial.mem_support_iff.mpr hp2_nz
        have hsum : p.1 + p.2 = m_f + m_g := Finset.mem_antidiagonal.mp hp
        have hle1 : key p.1 ≤ key m_f := hmf_max p.1 hp1_mem
        have hle2 : key p.2 ≤ key m_g := hmg_max p.2 hp2_mem
        have hw1 : monoWeight cost p.1 ≤ monoWeight cost m_f := hkey_fst_le hle1
        have hw2 : monoWeight cost p.2 ≤ monoWeight cost m_g := hkey_fst_le hle2
        have hw_sum : monoWeight cost p.1 + monoWeight cost p.2 =
            monoWeight cost m_f + monoWeight cost m_g := by
          rw [← monoWeight_add, ← monoWeight_add, hsum]
        have hw1_eq : monoWeight cost p.1 = monoWeight cost m_f := by omega
        have hw2_eq : monoWeight cost p.2 = monoWeight cost m_g := by omega
        have hl1 : toLex (fun k => p.1 (e.symm k)) ≤ toLex (fun k => m_f (e.symm k)) := by
          rw [Prod.Lex.le_iff] at hle1
          rcases hle1 with hlt | ⟨_, hle⟩
          · exact absurd hlt (by change ¬ (monoWeight cost p.1 < monoWeight cost m_f); omega)
          · exact hle
        have hl2 : toLex (fun k => p.2 (e.symm k)) ≤ toLex (fun k => m_g (e.symm k)) := by
          rw [Prod.Lex.le_iff] at hle2
          rcases hle2 with hlt | ⟨_, hle⟩
          · exact absurd hlt (by change ¬ (monoWeight cost p.2 < monoWeight cost m_g); omega)
          · exact hle
        have hl_sum :
            toLex (ofLex (toLex (fun k => p.1 (e.symm k))) +
              ofLex (toLex (fun k => p.2 (e.symm k)))) =
            toLex (ofLex (toLex (fun k => m_f (e.symm k))) +
              ofLex (toLex (fun k => m_g (e.symm k)))) := by
          apply congrArg toLex
          funext k
          have hk := congrFun (congrArg DFunLike.coe hsum) (e.symm k)
          simpa using hk
        obtain ⟨hl1_eq, hl2_eq⟩ := finLex_add_eq_iff hl1 hl2 hl_sum
        have hk1 : key p.1 = key m_f := by
          change toLex (monoWeight cost p.1, toLex (fun k => p.1 (e.symm k))) =
            toLex (monoWeight cost m_f, toLex (fun k => m_f (e.symm k)))
          rw [hw1_eq, hl1_eq]
        have hk2 : key p.2 = key m_g := by
          change toLex (monoWeight cost p.2, toLex (fun k => p.2 (e.symm k))) =
            toLex (monoWeight cost m_g, toLex (fun k => m_g (e.symm k)))
          rw [hw2_eq, hl2_eq]
        exact hpne (Prod.ext (hkey_inj hk1) (hkey_inj hk2))
      · intro hnotmem
        exact (hnotmem (by simp)).elim
    have hnz : (f * g).coeff (m_f + m_g) ≠ 0 := by
      rw [hcoeff]
      exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hmf_mem)
        (MvPolynomial.mem_support_iff.mp hmg_mem)
    have hmem : m_f + m_g ∈ (f * g).support := MvPolynomial.mem_support_iff.mpr hnz
    rw [hwf, hwg, ← monoWeight_add]
    exact Finset.le_sup (f := monoWeight cost) hmem

/-- Proof of Theorem P2.13 (unconditional multiplicativity of `weightedPolyDeg` and exact Wan
degree equality given split upper and lower bounds for an abstract degree function). -/
theorem tauceti_general_polynomial_wan_degree_proved
    {ι K : Type*} [Fintype ι] [Field K] (cost : ι → ℕ) :
    (∀ f g : MvPolynomial (Option ι) K, f ≠ 0 → g ≠ 0 →
      weightedPolyDeg cost (f * g) = weightedPolyDeg cost f + weightedPolyDeg cost g) ∧
    (∀ (wanDeg : MvPolynomial (Option ι) K → WithTop ℕ),
      (∀ f : MvPolynomial (Option ι) K, f ≠ 0 →
        wanDeg f ≤ ((1 + weightedPolyDeg cost f : ℕ) : WithTop ℕ)) →
      (∀ (f : MvPolynomial (Option ι) K) (N : ℕ),
        wanDeg f ≤ (N : WithTop ℕ) →
        ∀ m ∈ f.support, (m none + ∑ i : ι, m (some i) * cost i : ℤ) ≤ (N : ℤ) - 1) →
      ∀ f : MvPolynomial (Option ι) K, f ≠ 0 →
        wanDeg f = ((1 + weightedPolyDeg cost f : ℕ) : WithTop ℕ)) := by
  refine ⟨weightedPolyDeg_mul_proved cost, ?_⟩
  intro wanDeg hupper hlower f hf
  have hle : wanDeg f ≤ ((1 + weightedPolyDeg cost f : ℕ) : WithTop ℕ) := hupper f hf
  have hntop : wanDeg f ≠ ⊤ := ne_top_of_le_ne_top (WithTop.coe_ne_top) hle
  obtain ⟨N, hN⟩ := WithTop.ne_top_iff_exists.mp hntop
  have hN_le : N ≤ 1 + weightedPolyDeg cost f := WithTop.coe_le_coe.mp (hN.symm ▸ hle)
  have hfs : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  obtain ⟨m₀, hm₀_mem, hm₀_eq⟩ := Finset.exists_mem_eq_sup f.support hfs (monoWeight cost)
  have hlb := hlower f N (le_of_eq hN.symm) m₀ hm₀_mem
  have hdeg_eq : weightedPolyDeg cost f = m₀ none + ∑ i : ι, m₀ (some i) * cost i := hm₀_eq
  have hN_ge : 1 + weightedPolyDeg cost f ≤ N := by
    omega
  rw [← hN]
  exact congrArg (fun n : ℕ => (n : WithTop ℕ)) (le_antisymm hN_le hN_ge)

/-! ### P2.14: Field-Level Yoshida $\mathbb{F}_2$-Affine Basis Power Relation & Conditional Independence Transfer -/

private def zmod2Lift (x : ZMod 2) : ℤ := if x = 1 then 1 else 0

private lemma zmod2Lift_cast (x : ZMod 2) : ((zmod2Lift x : ℤ) : ZMod 2) = x := by
  fin_cases x
  · change ((if (0 : ZMod 2) = 1 then (1 : ℤ) else 0) : ZMod 2) = 0
    simp
  · change ((if (1 : ZMod 2) = 1 then (1 : ℤ) else 0) : ZMod 2) = 1
    simp

private lemma yoshidaProduct_eq_zpow {d : ℕ} {C : Type*} [Field C]
    (cPlus cMinus : Fin d → C) (hcM : ∀ τ, cMinus τ ≠ 0) (ε : Fin d → ZMod 2) :
    yoshidaProduct cPlus cMinus ε =
      (∏ τ : Fin d, cMinus τ) * ∏ τ : Fin d, (cPlus τ / cMinus τ) ^ zmod2Lift (ε τ) := by
  unfold yoshidaProduct
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ => ?_
  dsimp [zmod2Lift]
  split_ifs with h1
  · rw [zpow_one, mul_div_cancel₀ _ (hcM τ)]
  · rw [zpow_zero, mul_one]

private lemma exists_ratio_of_mem_adjoin {K L : Type*} [Field K] [Field L] [Algebra K L]
    (S : Set L) {x : L} (hx : x ∈ IntermediateField.adjoin K S) :
    ∃ a b : Algebra.adjoin K S, b ≠ 0 ∧ (b : L) * x = (a : L) := by
  let A : Subalgebra K L := Algebra.adjoin K S
  let φ : FractionRing A →ₐ[K] L := IsFractionRing.liftAlgHom (g := A.val) Subtype.val_injective
  have hφ_comp : ∀ a : A, φ (algebraMap A (FractionRing A) a) = (a : L) := by
    intro a
    change IsFractionRing.lift Subtype.val_injective (algebraMap A (FractionRing A) a) = (a : L)
    exact IsFractionRing.lift_algebraMap Subtype.val_injective a
  have hle : IntermediateField.adjoin K S ≤ φ.fieldRange := by
    refine IntermediateField.adjoin_le_iff.mpr fun s hs => ?_
    refine ⟨algebraMap A (FractionRing A) ⟨s, Algebra.subset_adjoin hs⟩, ?_⟩
    change φ (algebraMap A (FractionRing A) ⟨s, Algebra.subset_adjoin hs⟩) = s
    rw [hφ_comp]
  obtain ⟨y, hy⟩ := hle hx
  have hy' : φ y = x := hy
  obtain ⟨⟨a, ⟨b, hb_mem⟩⟩, hyb⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) y
  dsimp only at hyb
  have hb_nz : b ≠ 0 := nonZeroDivisors.ne_zero hb_mem
  have hby : algebraMap A (FractionRing A) b * y = algebraMap A (FractionRing A) a := by
    rw [← hyb]
    exact IsLocalization.mk'_spec' (FractionRing A) a ⟨b, hb_mem⟩
  refine ⟨a, b, hb_nz, ?_⟩
  have h1 := congrArg φ hby
  rw [map_mul, hy', hφ_comp, hφ_comp] at h1
  exact h1

private lemma isAlgebraic_of_mem_adjoin_subalgebra {K L : Type*} [Field K] [Field L] [Algebra K L]
    (S : Set L) {x : L} (hx : x ∈ IntermediateField.adjoin K S) :
    IsAlgebraic (Algebra.adjoin K S) x := by
  obtain ⟨a, b, hb_nz, hbx⟩ := exists_ratio_of_mem_adjoin S hx
  refine ⟨Polynomial.C b * Polynomial.X - Polynomial.C a, ?_, ?_⟩
  · intro hzero
    have h1 := congrArg (fun p : Polynomial (Algebra.adjoin K S) => p.coeff 1) hzero
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
      one_ne_zero, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at h1
    exact hb_nz h1
  · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    change (b : L) * x - (a : L) = 0
    rw [hbx, sub_self]

private lemma isAlgebraic_adjoin_of_isAlgebraic_intermediateField
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (S : Set L) {x : L} (hx : IsAlgebraic (IntermediateField.adjoin K S) x) :
    IsAlgebraic (Algebra.adjoin K S) x := by
  classical
  let A : Subalgebra K L := Algebra.adjoin K S
  let E : IntermediateField K L := IntermediateField.adjoin K S
  rcases hx with ⟨p, hp_nz, hp_eval⟩
  have hratio : ∀ i : ℕ, ∃ a b : A, b ≠ 0 ∧ (b : L) * (p.coeff i : L) = (a : L) :=
    fun i => exists_ratio_of_mem_adjoin S (p.coeff i).2
  choose a b hb_nz hba using hratio
  let B : A := ∏ i ∈ p.support, b i
  have hB_nz : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hb_nz i
  let coeffA : ℕ → A := fun i =>
    if hi : i ∈ p.support then a i * ∏ j ∈ p.support.erase i, b j else 0
  have hcoeffA_val : ∀ i : ℕ, (coeffA i : L) = (B : L) * (p.coeff i : L) := by
    intro i
    dsimp [coeffA]
    split_ifs with hi
    · have hB_split : B = b i * ∏ j ∈ p.support.erase i, b j :=
        (Finset.mul_prod_erase p.support b hi).symm
      calc ((a i * ∏ j ∈ p.support.erase i, b j : A) : L)
          = (a i : L) * ((∏ j ∈ p.support.erase i, b j : A) : L) := by simp
        _ = ((b i : L) * (p.coeff i : L)) * ((∏ j ∈ p.support.erase i, b j : A) : L) := by
              rw [hba i]
        _ = ((b i : L) * ((∏ j ∈ p.support.erase i, b j : A) : L)) * (p.coeff i : L) := by ring
        _ = (B : L) * (p.coeff i : L) := by rw [hB_split]; simp
    · have hp0 : p.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      simp [hp0]
  let q : Polynomial A := ∑ i ∈ p.support, Polynomial.monomial i (coeffA i)
  refine ⟨q, ?_, ?_⟩
  · intro hq0
    obtain ⟨i₀, hi₀⟩ := Polynomial.support_nonempty.mpr hp_nz
    have hci : q.coeff i₀ = 0 := by rw [hq0, Polynomial.coeff_zero]
    have hq_coeff : q.coeff i₀ = coeffA i₀ := by
      dsimp [q]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i₀]
      · simp
      · intro j _ hne
        simp [Polynomial.coeff_monomial, hne]
      · intro hnot
        exact absurd hi₀ hnot
    have hval0 : (coeffA i₀ : L) = 0 := by rw [← hq_coeff, hci]; rfl
    rw [hcoeffA_val i₀] at hval0
    have hBL_nz : (B : L) ≠ 0 := fun h0 => hB_nz (Subtype.ext h0)
    have hpL_nz : (p.coeff i₀ : L) ≠ 0 :=
      fun h0 => (Polynomial.mem_support_iff.mp hi₀) (Subtype.ext h0)
    exact mul_ne_zero hBL_nz hpL_nz hval0
  · have hq_eval : Polynomial.aeval x q = (B : L) * Polynomial.aeval x p := by
      have hp_sum : Polynomial.aeval x p = ∑ i ∈ p.support, (p.coeff i : L) * x ^ i := by
        conv_lhs => rw [p.as_sum_support]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Polynomial.aeval_monomial]
      rw [hp_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Polynomial.aeval_monomial]
      change (coeffA i : L) * x ^ i = (B : L) * ((p.coeff i : L) * x ^ i)
      rw [hcoeffA_val i]
      ring
    rw [hq_eval, hp_eval, mul_zero]

private lemma isAlgebraic_inv_field {E L : Type*} [Field E] [Field L] [Algebra E L]
    {x : L} (hx : IsAlgebraic E x) : IsAlgebraic E x⁻¹ := by
  by_cases hx0 : x = 0
  · rw [hx0, _root_.inv_zero]
    exact isAlgebraic_zero
  · rcases hx with ⟨p, hp_nz, hp_eval⟩
    refine ⟨p.reverse, ?_, ?_⟩
    · intro hrev
      exact hp_nz (Polynomial.reverse_eq_zero.mp hrev)
    · let _ : Invertible x := invertibleOfNonzero hx0
      rw [Polynomial.aeval_def] at hp_eval ⊢
      simpa only [invOf_eq_inv] using
        (Polynomial.eval₂_reverse_eq_zero_iff (algebraMap E L) x p).mpr hp_eval

private lemma isAlgebraic_of_zpow_mem {E L : Type*} [Field E] [Field L] [Algebra E L]
    {x : L} {D : ℤ} (hD : D ≠ 0) {c : E} (hc : c ≠ 0) (heq : x ^ D = algebraMap E L c) :
    IsAlgebraic E x := by
  cases D with
  | ofNat n =>
    have hn : n ≠ 0 := by
      intro h0
      subst h0
      exact hD rfl
    refine ⟨Polynomial.X ^ n - Polynomial.C c, ?_, ?_⟩
    · exact Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hn) c
    · simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      simpa only [Int.ofNat_eq_natCast, zpow_natCast, sub_eq_zero] using heq
  | negSucc n =>
    have hxn : x ≠ 0 := by
      intro hx0
      rw [hx0, zero_zpow _ (Int.negSucc_ne_zero n)] at heq
      exact hc ((map_eq_zero_iff (algebraMap E L) (RingHom.injective _)).mp heq.symm)
    have hmul : algebraMap E L c * x ^ (n + 1) = 1 := by
      rw [← heq, zpow_negSucc, inv_mul_cancel₀ (pow_ne_zero (n + 1) hxn)]
    refine ⟨Polynomial.C c * Polynomial.X ^ (n + 1) - 1, ?_, ?_⟩
    · intro hzero
      have h1 := congrArg (fun p : Polynomial E => p.coeff (n + 1)) hzero
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ↓reduceIte, mul_one, Polynomial.coeff_one, Nat.succ_ne_zero, sub_zero,
        Polynomial.coeff_zero] at h1
      exact hc h1
    · simp only [map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, map_one]
      rw [hmul, sub_self]

/-- Proof of Theorem P2.14 (Yoshida signed product membership in `IntermediateField.adjoin K (Set.range gen)`,
odd-determinant power relation for every $\mathbb{F}_2$-affine basis, and conditional algebraic
independence transfer given `AlgebraicIndependent K gen`). -/
theorem tauceti_yoshida_affine_basis_field_indep_proved
    {K C : Type*} [Field K] [Field C] [Algebra K C]
    {d : ℕ} (t : C) (cPlus cMinus : Fin d → C)
    (ht : t ≠ 0) (hcP : ∀ τ, cPlus τ ≠ 0) (hcM : ∀ τ, cMinus τ ≠ 0) :
    let P₀ : C := ∏ τ : Fin d, cMinus τ
    let r : Fin d → C := fun τ => cPlus τ / cMinus τ
    let gen : Option (Option (Fin d)) → C := Option.elim' t (Option.elim' P₀ r)
    (∀ ε : Fin d → ZMod 2,
      yoshidaProduct cPlus cMinus ε ∈ IntermediateField.adjoin K (Set.range gen)) ∧
    (∀ (ε : Fin (d + 1) → (Fin d → ZMod 2)), IsF2AffineBasis ε →
      (∀ η : Fin d → ZMod 2,
        ∃ (D : ℤ) (a : Fin (d + 1) → ℤ), D % 2 ≠ 0 ∧
          (yoshidaProduct cPlus cMinus η) ^ D =
            ∏ j : Fin (d + 1), (yoshidaProduct cPlus cMinus (ε j)) ^ (a j)) ∧
      (AlgebraicIndependent K gen →
        AlgebraicIndependent K (Option.elim' t (fun j => yoshidaProduct cPlus cMinus (ε j))) ∧
        ∀ (lam : Fin (d + 1) → K), (∀ j, lam j ≠ 0) → ∀ (m : Fin (d + 1) → ℕ),
          AlgebraicIndependent K
            (Option.elim' t (fun j =>
              algebraMap K C (lam j) * t ^ (d * m j) * yoshidaProduct cPlus cMinus (ε j))))) := by
  classical
  intro P₀ r gen
  have _ := ht
  have hP₀_nz : P₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun τ _ => hcM τ
  have hr_nz : ∀ τ : Fin d, r τ ≠ 0 := fun τ => div_ne_zero (hcP τ) (hcM τ)
  have hu_nz : ∀ η : Fin d → ZMod 2, yoshidaProduct cPlus cMinus η ≠ 0 := by
    intro η
    unfold yoshidaProduct
    refine Finset.prod_ne_zero_iff.mpr fun τ _ => ?_
    split_ifs
    · exact hcP τ
    · exact hcM τ
  have hmem : ∀ ε : Fin d → ZMod 2,
      yoshidaProduct cPlus cMinus ε ∈ IntermediateField.adjoin K (Set.range gen) := by
    intro ε
    rw [yoshidaProduct_eq_zpow cPlus cMinus hcM ε]
    refine mul_mem (IntermediateField.subset_adjoin K _ ⟨some none, rfl⟩) ?_
    refine prod_mem fun τ _ => ?_
    dsimp [zmod2Lift]
    split_ifs
    · rw [zpow_one]
      exact IntermediateField.subset_adjoin K _ ⟨some (some τ), rfl⟩
    · rw [zpow_zero]
      exact one_mem _
  refine ⟨hmem, ?_⟩
  intro ε hbasis
  have hrel : ∀ η : Fin d → ZMod 2,
      ∃ (D : ℤ) (a : Fin (d + 1) → ℤ), D % 2 ≠ 0 ∧
        (yoshidaProduct cPlus cMinus η) ^ D =
          ∏ j : Fin (d + 1), (yoshidaProduct cPlus cMinus (ε j)) ^ (a j) := by
    let v : Fin (d + 1) → Fin d → ℤ := fun j τ => zmod2Lift (ε j τ)
    let A : Matrix (Fin d) (Fin d) ℤ := fun τ j => v j.succ τ - v 0 τ
    let D : ℤ := A.det
    have hD_odd : D % 2 ≠ 0 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      let A2 : Matrix (Fin d) (Fin d) (ZMod 2) := A.map (Int.castRingHom (ZMod 2))
      have hA2_det_nz : A2.det ≠ 0 := by
        intro hdet0
        obtain ⟨w, hw_nz, hw_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
        have hlin : ∑ j : Fin d, w j • (ε j.succ - ε 0) = 0 := by
          ext τ
          have hτ := congrFun hw_mul τ
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, A2] at hτ
          simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply]
          rw [← hτ]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hA2_ij : (A.map (Int.castRingHom (ZMod 2))) τ j = ε j.succ τ - ε 0 τ := by
            change ((zmod2Lift (ε j.succ τ) - zmod2Lift (ε 0 τ) : ℤ) : ZMod 2) =
              ε j.succ τ - ε 0 τ
            rw [Int.cast_sub, zmod2Lift_cast, zmod2Lift_cast]
          rw [hA2_ij]
          ring
        have hw0 : ∀ j : Fin d, w j = 0 := Fintype.linearIndependent_iff.mp hbasis w hlin
        exact hw_nz (funext hw0)
      have hcast : ((D : ℤ) : ZMod 2) ≠ 0 := by
        have hmap : ((D : ℤ) : ZMod 2) = A2.det := by
          dsimp [D, A2]
          exact RingHom.map_det (Int.castRingHom (ZMod 2)) A
        rwa [hmap]
      intro hmod
      apply hcast
      have hdvd : (2 : ℤ) ∣ D := Int.dvd_of_emod_eq_zero hmod
      rcases hdvd with ⟨q, hq⟩
      rw [hq, Int.cast_mul]
      change (2 : ZMod 2) * (q : ZMod 2) = 0
      have h2 : (2 : ZMod 2) = 0 := CharP.cast_eq_zero (ZMod 2) 2
      rw [h2, zero_mul]
    intro η
    let w : Fin d → ℤ := fun τ => zmod2Lift (η τ) - v 0 τ
    let b : Fin d → ℤ := A.adjugate *ᵥ w
    let a : Fin (d + 1) → ℤ := Fin.cons (D - ∑ j : Fin d, b j) b
    refine ⟨D, a, hD_odd, ?_⟩
    have hAb : A *ᵥ b = D • w := by
      dsimp [b, D]
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    have ha_sum : ∑ j : Fin (d + 1), a j = D := by
      rw [Fin.sum_univ_succ]
      simp [a]
    have ha_v : ∀ τ : Fin d, ∑ j : Fin (d + 1), a j * v j τ = D * zmod2Lift (η τ) := by
      intro τ
      rw [Fin.sum_univ_succ]
      simp only [a, Fin.cons_zero, Fin.cons_succ]
      have hτ := congrFun hAb τ
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, A, w] at hτ
      have hrew : (D - ∑ j : Fin d, b j) * v 0 τ + ∑ j : Fin d, b j * v j.succ τ =
          D * v 0 τ + ∑ j : Fin d, (v j.succ τ - v 0 τ) * b j := by
        rw [sub_mul, Finset.sum_mul]
        have hsub : ∑ j : Fin d, (v j.succ τ - v 0 τ) * b j =
            (∑ j : Fin d, b j * v j.succ τ) - ∑ j : Fin d, b j * v 0 τ := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsub]
        ring
      rw [hrew, hτ]
      ring
    rw [yoshidaProduct_eq_zpow cPlus cMinus hcM η]
    have hrhs : ∏ j : Fin (d + 1), (yoshidaProduct cPlus cMinus (ε j)) ^ (a j) =
        P₀ ^ D * ∏ τ : Fin d, (r τ) ^ (D * zmod2Lift (η τ)) := by
      calc ∏ j : Fin (d + 1), (yoshidaProduct cPlus cMinus (ε j)) ^ (a j)
          = ∏ j : Fin (d + 1), (P₀ * ∏ τ : Fin d, (r τ) ^ (v j τ)) ^ (a j) := by
              refine Finset.prod_congr rfl fun j _ => ?_
              rw [yoshidaProduct_eq_zpow cPlus cMinus hcM (ε j)]
        _ = (∏ j : Fin (d + 1), P₀ ^ (a j)) *
              ∏ j : Fin (d + 1), ∏ τ : Fin d, ((r τ) ^ (v j τ)) ^ (a j) := by
              simp_rw [mul_zpow, prod_zpow_eq, Finset.prod_mul_distrib]
        _ = P₀ ^ (∑ j : Fin (d + 1), a j) *
              ∏ τ : Fin d, ∏ j : Fin (d + 1), (r τ) ^ (a j * v j τ) := by
              rw [zpow_sum_eq_prod hP₀_nz, Finset.prod_comm]
              congr 1
              refine Finset.prod_congr rfl fun τ _ => Finset.prod_congr rfl fun j _ => ?_
              rw [← zpow_mul, mul_comm]
        _ = P₀ ^ D * ∏ τ : Fin d, (r τ) ^ (D * zmod2Lift (η τ)) := by
              rw [ha_sum]
              congr 1
              refine Finset.prod_congr rfl fun τ _ => ?_
              rw [← zpow_sum_eq_prod (hr_nz τ), ha_v τ]
    rw [hrhs, mul_zpow]
    change P₀ ^ D * (∏ τ : Fin d, (r τ) ^ zmod2Lift (η τ)) ^ D =
      P₀ ^ D * ∏ τ : Fin d, (r τ) ^ (D * zmod2Lift (η τ))
    congr 1
    rw [prod_zpow_eq]
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [← zpow_mul, mul_comm]
  refine ⟨hrel, ?_⟩
  intro hgen
  have hind_fam :
      AlgebraicIndependent K (Option.elim' t (fun j => yoshidaProduct cPlus cMinus (ε j))) := by
    let L : IntermediateField K C := IntermediateField.adjoin K (Set.range gen)
    let genL : Option (Option (Fin d)) → L :=
      fun x => ⟨gen x, IntermediateField.subset_adjoin K _ ⟨x, rfl⟩⟩
    let fam : Option (Fin (d + 1)) → C :=
      Option.elim' t (fun j => yoshidaProduct cPlus cMinus (ε j))
    have hfam_mem : ∀ x, fam x ∈ L := by
      intro x
      cases x with
      | none => exact IntermediateField.subset_adjoin K _ ⟨none, rfl⟩
      | some j => exact hmem (ε j)
    let famL : Option (Fin (d + 1)) → L := fun x => ⟨fam x, hfam_mem x⟩
    have hgenL_ind : AlgebraicIndependent K genL := by
      rw [algebraicIndependent_iff]
      intro P hP
      apply algebraicIndependent_iff.mp hgen P
      have h1 := congrArg L.val.toRingHom hP
      have hcomp : L.val.toRingHom.comp (algebraMap K L) = algebraMap K C := by ext c; rfl
      rw [map_zero, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂, hcomp] at h1
      exact h1
    have htop_genL : IntermediateField.adjoin K (Set.range genL) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      have hy_mem : (y : C) ∈ IntermediateField.adjoin K (Set.range gen) := y.2
      have hmap : (IntermediateField.adjoin K (Set.range genL)).map L.val =
          IntermediateField.adjoin K (Set.range gen) := by
        rw [IntermediateField.adjoin_map, ← Set.range_comp]
        rfl
      rw [← hmap] at hy_mem
      rcases hy_mem with ⟨z, hz, hzy⟩
      have : z = y := Subtype.ext hzy
      rwa [← this]
    have hgenL_alg : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range genL)) L := by
      constructor
      intro y
      have hy_mem : y ∈ IntermediateField.adjoin K (Set.range genL) := by rw [htop_genL]; trivial
      exact isAlgebraic_of_mem_adjoin_subalgebra (Set.range genL) hy_mem
    have hgenL_tb : IsTranscendenceBasis K genL :=
      (AlgebraicIndependent.isTranscendenceBasis_iff_isAlgebraic hgenL_ind).mpr hgenL_alg
    let E_fam : IntermediateField K L := IntermediateField.adjoin K (Set.range famL)
    have hL_alg_over_E : ∀ y : L, IsAlgebraic E_fam y := by
      have hu_alg : ∀ η : Fin d → ZMod 2,
          IsAlgebraic E_fam (⟨yoshidaProduct cPlus cMinus η, hmem η⟩ : L) := by
        intro η
        obtain ⟨D, a, hD_odd, hpow⟩ := hrel η
        have hD_nz : D ≠ 0 := fun h0 => hD_odd (by simp [h0])
        let cL : L := ∏ j : Fin (d + 1), (famL (some j)) ^ (a j)
        have hcL_mem : cL ∈ E_fam :=
          prod_mem fun j _ => zpow_mem (IntermediateField.subset_adjoin K (Set.range famL) ⟨some j, rfl⟩) _
        let cE : E_fam := ⟨cL, hcL_mem⟩
        have hcL_val : (cL : C) = ∏ j : Fin (d + 1), (yoshidaProduct cPlus cMinus (ε j)) ^ (a j) := by
          change L.val (∏ j : Fin (d + 1), (famL (some j)) ^ (a j)) = _
          rw [map_prod]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [map_zpow₀]
          rfl
        have hcE_nz : cE ≠ 0 := by
          intro h0
          have hcC : (cL : C) = 0 := congrArg (fun z : E_fam => ((z : L) : C)) h0
          have hprod_nz : ∏ j : Fin (d + 1), (yoshidaProduct cPlus cMinus (ε j)) ^ (a j) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hu_nz (ε j))
          exact hprod_nz (hcL_val.symm.trans hcC)
        have heqL : (⟨yoshidaProduct cPlus cMinus η, hmem η⟩ : L) ^ D = algebraMap E_fam L cE := by
          apply Subtype.ext
          change L.val ((⟨yoshidaProduct cPlus cMinus η, hmem η⟩ : L) ^ D) = (cL : C)
          rw [map_zpow₀, hcL_val]
          exact hpow
        exact isAlgebraic_of_zpow_mem hD_nz hcE_nz heqL
      have hgenL_algE : ∀ x : Option (Option (Fin d)), IsAlgebraic E_fam (genL x) := by
        intro x
        cases x with
        | none =>
          have htE : genL none ∈ E_fam :=
            IntermediateField.subset_adjoin K _ ⟨none, rfl⟩
          exact isAlgebraic_algebraMap (⟨genL none, htE⟩ : E_fam)
        | some o =>
          cases o with
          | none =>
            have hP0_eq : genL (some none) = ⟨yoshidaProduct cPlus cMinus 0, hmem 0⟩ := by
              apply Subtype.ext
              simp [genL, gen, P₀, yoshidaProduct]
            rw [hP0_eq]
            exact hu_alg 0
          | some τ =>
            let ητ : Fin d → ZMod 2 := Pi.single τ 1
            have hu_ητ : yoshidaProduct cPlus cMinus ητ = P₀ * r τ := by
              rw [yoshidaProduct_eq_zpow cPlus cMinus hcM ητ]
              congr 1
              rw [Finset.prod_eq_single τ]
              · simp [ητ, zmod2Lift, r]
              · intro τ' _ hne
                simp [ητ, Pi.single_eq_of_ne hne, zmod2Lift]
              · intro hnotmem
                exact absurd (Finset.mem_univ τ) hnotmem
            have hP0_eq : genL (some none) = ⟨yoshidaProduct cPlus cMinus 0, hmem 0⟩ := by
              apply Subtype.ext
              simp [genL, gen, P₀, yoshidaProduct]
            have hr_eq : genL (some (some τ)) =
                (⟨yoshidaProduct cPlus cMinus ητ, hmem ητ⟩ : L) * (genL (some none))⁻¹ := by
              apply Subtype.ext
              change r τ = yoshidaProduct cPlus cMinus ητ * P₀⁻¹
              rw [hu_ητ, mul_comm P₀ (r τ), mul_inv_cancel_right₀ hP₀_nz]
            rw [hr_eq, hP0_eq]
            exact (hu_alg ητ).mul (isAlgebraic_inv_field (hu_alg 0))
      let S_alg : IntermediateField K L :=
        { carrier := {y : L | IsAlgebraic E_fam y}
          mul_mem' := fun hx hy => hx.mul hy
          one_mem' := isAlgebraic_one
          add_mem' := fun hx hy => hx.add hy
          zero_mem' := isAlgebraic_zero
          algebraMap_mem' := fun c => isAlgebraic_algebraMap (algebraMap K E_fam c)
          inv_mem' := fun _ hx => isAlgebraic_inv_field hx }
      have hle_alg : IntermediateField.adjoin K (Set.range genL) ≤ S_alg := by
        refine IntermediateField.adjoin_le_iff.mpr ?_
        rintro _ ⟨i, rfl⟩
        exact hgenL_algE i
      intro y
      have hy_mem : y ∈ IntermediateField.adjoin K (Set.range genL) := by rw [htop_genL]; trivial
      exact hle_alg hy_mem
    have hL_alg_over_A : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range famL)) L :=
      ⟨fun y => isAlgebraic_adjoin_of_isAlgebraic_intermediateField (Set.range famL) (hL_alg_over_E y)⟩
    have htrdeg : Cardinal.lift #(Option (Fin (d + 1))) ≤ Cardinal.lift (Algebra.trdeg K L) := by
      rw [← hgenL_tb.lift_cardinalMk_eq_trdeg]
      simp [Cardinal.mk_fintype]
    have hfamL_tb : IsTranscendenceBasis K famL :=
      Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite K famL htrdeg
    rw [algebraicIndependent_iff]
    intro P hP
    apply algebraicIndependent_iff.mp hfamL_tb.1 P
    apply Subtype.ext
    have hcomp : L.val.toRingHom.comp (algebraMap K L) = algebraMap K C := by ext c; rfl
    change L.val.toRingHom (MvPolynomial.eval₂ (algebraMap K L) famL P) = 0
    rw [MvPolynomial.hom_eval₂, hcomp]
    exact hP
  refine ⟨hind_fam, ?_⟩
  intro lam hlam m
  have hshift := tauceti_alg_indep_scaling_and_tate_shift_proved t
    (fun j => yoshidaProduct cPlus cMinus (ε j)) hind_fam lam hlam (fun j => ((d * m j : ℕ) : ℤ))
  simpa only [zpow_natCast] using hshift

/-! ### P2.16: Actual `IntermediateField` Transcendence-Basis Tower Law & Squeeze -/

/-- Proof of Theorem P2.16 (actual `IntermediateField` transcendence-basis tower law `a + b = c`
and numerical dimension squeeze given the bounds). -/
theorem tauceti_intermediate_field_tower_law_proved
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (E : IntermediateField K F)
    {a b c : ℕ}
    (b₁ : Fin a → E) (hb₁ : IsTranscendenceBasis K b₁)
    (b₂ : Fin b → F) (hb₂ : IsTranscendenceBasis E b₂)
    (b₃ : Fin c → F) (hb₃ : IsTranscendenceBasis K b₃) :
    IsTranscendenceBasis K (Sum.elim (fun i => (b₁ i : F)) b₂) ∧
    a + b = c ∧
    (∀ d_C d_U : ℕ, a ≤ d_C → b ≤ d_U - d_C → c = d_U → d_C ≤ d_U → a = d_C) := by
  have hcomb_swap : IsTranscendenceBasis K (Sum.elim b₂ (algebraMap E F ∘ b₁)) :=
    hb₁.sumElim_comp hb₂
  have hcomb : IsTranscendenceBasis K (Sum.elim (fun i => (b₁ i : F)) b₂) := by
    have heq : (Sum.elim (fun i => (b₁ i : F)) b₂) =
        (Sum.elim b₂ (algebraMap E F ∘ b₁)) ∘ Equiv.sumComm (Fin a) (Fin b) := by
      funext x
      cases x <;> rfl
    rw [heq]
    exact hcomb_swap.comp_equiv (Equiv.sumComm (Fin a) (Fin b))
  have hcard : a + b = c := by
    have hmk := hcomb.lift_cardinalMk_eq hb₃
    have hcard_eq : ((a + b : ℕ) : Cardinal) = (c : Cardinal) := by
      simpa [Cardinal.mk_fintype, Cardinal.lift_natCast] using hmk
    exact Nat.cast_injective hcard_eq
  refine ⟨hcomb, hcard, ?_⟩
  intro d_C d_U ha hb hc hle
  omega

end SiegelHilbert118TauCeti
end
end
