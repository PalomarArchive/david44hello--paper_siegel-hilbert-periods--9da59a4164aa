/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import SiegelHilbert118.Defs.Basic
public import SiegelHilbert118.Defs.Hypotheses
public import SiegelHilbert118.Proofs.Section6_HilbertAsai
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases

/-! # Section 7 Proofs: Higher-Rank Disjointness, Relative Mixed Nori Reduction, and Non-Vacuity

Pure Mathlib proofs and concrete `RatFunc ℚ` non-vacuity witnesses for Section 7 of
*Siegel $\mathrm{GSp}_4$ and Hilbert Automorphic Motives*:
1. `lie_type_and_adjoint_weight_separation_proved`: $\dim_{\mathbb{Q}} \mathfrak{sp}_4(\mathbb{Q}) = 10 \neq 3 = \dim_{\mathbb{Q}} \mathfrak{sl}_2(\mathbb{Q})$,
   Siegel and Hilbert adjoint Sen-weight separation, and $G_{\mathbb{Q}}$-transitivity exclusion;
2. `thm_5_grand_disjointness_and_nori_proved`: fiber-product squeeze, Tannakian subcategory
   tower-law squeeze, and relative mixed Nori inequality;
3. `nonvacuity_all_hypotheses_proved`: simultaneous concrete Mathlib witnesses for every
   external input record in `SiegelHilbert118/Defs/Hypotheses.lean`, including Kurokawa
   $\kappa = 20, w = 37$ witnesses for `SiegelStdLInput` and `WanBoundsModel` and a degree-$2$
   witness for `SignedShimuraInput` over `RatFunc ℚ` with constant subfield `ℚ`. -/

@[expose] public section
noncomputable section

namespace SiegelHilbert118

open Matrix Finset

/-! ### Helper Lemmas -/

private def sp4ToMatRat (v : Fin 10 → ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun i j => match i, j with
    | 0, 0 => v 0 | 0, 1 => v 1 | 0, 2 =>  v 4 | 0, 3 =>  v 5
    | 1, 0 => v 2 | 1, 1 => v 3 | 1, 2 =>  v 5 | 1, 3 =>  v 6
    | 2, 0 => v 7 | 2, 1 => v 8 | 2, 2 => -v 0 | 2, 3 => -v 2
    | 3, 0 => v 8 | 3, 1 => v 9 | 3, 2 => -v 1 | 3, 3 => -v 3

private def sp4FromMatRat (X : Matrix (Fin 4) (Fin 4) ℚ) : Fin 10 → ℚ :=
  fun k => match k with
    | 0 => X 0 0 | 1 => X 0 1 | 2 => X 1 0 | 3 => X 1 1
    | 4 => X 0 2 | 5 => X 0 3 | 6 => X 1 3
    | 7 => X 2 0 | 8 => X 2 1 | 9 => X 3 1

private theorem symplecticJ_mul_rat (X : Matrix (Fin 4) (Fin 4) ℚ) (i j : Fin 4) :
    (symplecticJ ℚ * X) i j =
      match i with
      | 0 => X 2 j
      | 1 => X 3 j
      | 2 => -X 0 j
      | 3 => -X 1 j := by
  fin_cases i <;> simp [symplecticJ, Matrix.mul_apply, Fin.sum_univ_four]

private theorem transpose_mul_symplecticJ_rat (X : Matrix (Fin 4) (Fin 4) ℚ) (i j : Fin 4) :
    (X.transpose * symplecticJ ℚ) i j =
      match j with
      | 0 => -X 2 i
      | 1 => -X 3 i
      | 2 => X 0 i
      | 3 => X 1 i := by
  fin_cases j <;> simp [symplecticJ, Matrix.mul_apply, Fin.sum_univ_four]

private theorem sp4ToMatRat_mem (v : Fin 10 → ℚ) :
    sp4ToMatRat v ∈ sp4LieSubmodule ℚ := by
  change (sp4ToMatRat v).transpose * symplecticJ ℚ + symplecticJ ℚ * sp4ToMatRat v = 0
  ext i j
  rw [Matrix.add_apply, transpose_mul_symplecticJ_rat, symplecticJ_mul_rat, Matrix.zero_apply]
  fin_cases i <;> fin_cases j <;> (dsimp [sp4ToMatRat]; ring)

/-- Explicit $\mathbb{Q}$-linear equivalence $\mathbb{Q}^{10} \simeq_{\mathbb{Q}} \mathfrak{sp}_4(\mathbb{Q})$. -/
private def sp4LinearEquivRat :
    (Fin 10 → ℚ) ≃ₗ[ℚ] sp4LieSubmodule ℚ where
  toFun v := ⟨sp4ToMatRat v, sp4ToMatRat_mem v⟩
  map_add' u v := by
    apply Subtype.ext
    ext i j
    rw [Submodule.coe_add, Matrix.add_apply]
    fin_cases i <;> fin_cases j <;> dsimp [sp4ToMatRat, Pi.add_apply]
    all_goals ring
  map_smul' c v := by
    apply Subtype.ext
    ext i j
    rw [SetLike.val_smul, RingHom.id_apply, Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;> dsimp [sp4ToMatRat, Pi.smul_apply, smul_eq_mul]
    all_goals ring
  invFun X := sp4FromMatRat X.1
  left_inv v := by
    ext i
    fin_cases i <;> rfl
  right_inv X := by
    have hX : X.1.transpose * symplecticJ ℚ + symplecticJ ℚ * X.1 = 0 := X.2
    have hent : ∀ i j : Fin 4,
        (X.1.transpose * symplecticJ ℚ) i j + (symplecticJ ℚ * X.1) i j = 0 := fun i j => by
      simpa only [Matrix.add_apply, Matrix.zero_apply] using congrFun (congrFun hX i) j
    have h01 : -X.1 3 0 + X.1 2 1 = 0 := by simpa [transpose_mul_symplecticJ_rat, symplecticJ_mul_rat] using hent 0 1
    have h02 : X.1 0 0 + X.1 2 2 = 0 := by simpa [transpose_mul_symplecticJ_rat, symplecticJ_mul_rat] using hent 0 2
    have h03 : X.1 1 0 + X.1 2 3 = 0 := by simpa [transpose_mul_symplecticJ_rat, symplecticJ_mul_rat] using hent 0 3
    have h12 : X.1 0 1 + X.1 3 2 = 0 := by simpa [transpose_mul_symplecticJ_rat, symplecticJ_mul_rat] using hent 1 2
    have h13 : X.1 1 1 + X.1 3 3 = 0 := by simpa [transpose_mul_symplecticJ_rat, symplecticJ_mul_rat] using hent 1 3
    have h23 : X.1 1 2 + -X.1 0 3 = 0 := by simpa [transpose_mul_symplecticJ_rat, symplecticJ_mul_rat] using hent 2 3
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [sp4ToMatRat, sp4FromMatRat, Matrix.of_apply]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact (by linear_combination -h23 : X.1 0 3 = X.1 1 2)
    · rfl
    · rfl
    · rfl
    · exact (by linear_combination -h02 : -X.1 0 0 = X.1 2 2)
    · exact (by linear_combination -h03 : -X.1 1 0 = X.1 2 3)
    · exact (by linear_combination h01 : X.1 2 1 = X.1 3 0)
    · rfl
    · exact (by linear_combination -h12 : -X.1 0 1 = X.1 3 2)
    · exact (by linear_combination -h13 : -X.1 1 1 = X.1 3 3)

private theorem sp4_finrank_rat :
    Module.finrank ℚ (sp4LieSubmodule ℚ) = 10 := by
  rw [← sp4LinearEquivRat.finrank_eq, Module.finrank_fin_fun]

/-- `RatFunc.intDegree` of `RatFunc.X ^ b` equals `b` for every integer `b : ℤ`. -/
private theorem ratFunc_intDegree_X_zpow (b : ℤ) :
    ((RatFunc.X : RatFunc ℚ) ^ b).intDegree = b := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hX_deg : (RatFunc.X : RatFunc ℚ).intDegree = 1 := RatFunc.intDegree_X
  have hnat : ∀ n : ℕ, ((RatFunc.X : RatFunc ℚ) ^ n).intDegree = (n : ℤ) := by
    intro n
    induction n with
    | zero => simp [RatFunc.intDegree_one]
    | succ n ih =>
      rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero n hX) hX, ih, hX_deg]
      push_cast
      ring
  cases b with
  | ofNat n =>
    simpa using hnat n
  | negSucc n =>
    rw [zpow_negSucc, RatFunc.intDegree_inv, hnat (n + 1)]
    rfl

/-- Multiplication by a nonzero rational constant preserves `RatFunc.intDegree`. -/
private theorem ratFunc_intDegree_of_algProp
    {u v : RatFunc ℚ}
    (h : AlgProportional (algebraMap ℚ (RatFunc ℚ)).fieldRange u v) :
    u.intDegree = v.intDegree := by
  rcases h with ⟨hu, hv, huv⟩
  rcases huv with ⟨c, hc⟩
  have hC_eq : (RatFunc.C c : RatFunc ℚ) = u / v := by
    have h1 : (RatFunc.C c : RatFunc ℚ) = (c : RatFunc ℚ) := map_ratCast RatFunc.C c
    have h2 : (c : RatFunc ℚ) = u / v := by
      rw [← map_ratCast (algebraMap ℚ (RatFunc ℚ)) c]
      exact hc
    exact h1.trans h2
  have hC_ne : (RatFunc.C c : RatFunc ℚ) ≠ 0 := by
    rw [hC_eq]
    exact div_ne_zero hu hv
  have hu_eq : u = RatFunc.C c * v := (div_eq_iff hv).mp hC_eq.symm
  rw [hu_eq, RatFunc.intDegree_mul hC_ne hv, RatFunc.intDegree_C, zero_add]

/-- Reflexive `AlgProportional` helper for equal nonzero elements. -/
private theorem algProp_of_eq {C : Type*} [Field C] {k : Subfield C} {u v : C}
    (hu : u ≠ 0) (heq : u = v) : AlgProportional k u v := by
  subst heq
  refine ⟨hu, hu, ?_⟩
  rw [div_self hu]
  exact k.one_mem

/-! ### Proved Section 7 Theorems -/

/-- Proved counterpart of `lie_type_and_adjoint_weight_separation`. -/
theorem lie_type_and_adjoint_weight_separation_proved :
    (Module.finrank ℚ (sp4LieSubmodule ℚ) ≠ Module.finrank ℚ (sl2LieSubmodule ℚ)) ∧
    (∀ (w w_min : ℕ), 3 ≤ w_min → w_min ≤ w →
      (∀ q : SimpleFactorProfile, q.maxAdjWeight ≤ 1 →
        AdjointWeightSeparated ⟨.sp4, w⟩ q) ∧
      (∀ w_h : ℕ, AdjointWeightSeparated ⟨.sp4, w⟩ ⟨.sl2, w_h⟩) ∧
      (∀ q : SimpleFactorProfile, q.maxAdjWeight ≤ w_min - 1 →
        AdjointWeightSeparated ⟨.sp4, w⟩ q)) ∧
    (∀ (k_τ : ℕ), 3 ≤ k_τ →
      (∀ w_s : ℕ, AdjointWeightSeparated ⟨.sl2, k_τ - 1⟩ ⟨.sp4, w_s⟩) ∧
      (∀ q : SimpleFactorProfile, q.maxAdjWeight ≤ 1 →
        AdjointWeightSeparated ⟨.sl2, k_τ - 1⟩ q)) ∧
    (∀ {G S X : Type*} [Group G] [MulAction G S] [MulAction G X]
      (eqv : X → X → Prop),
      Equivalence eqv →
      (∀ (g : G) (x y : X), eqv x y → eqv (g • x) (g • y)) →
      ∀ (f : S → X), (∀ (g : G) (τ : S), g • f τ = f (g • τ)) →
      ∀ (c : X), (∀ (g : G), g • c = c) →
      (∀ τ₁ τ₂ : S, ∃ g : G, g • τ₁ = τ₂) →
      ∀ τ₁ τ₂ : S, eqv (f τ₁) c → eqv (f τ₁) (f τ₂)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sp4_finrank_rat, sl2_finrank_eq ℚ]
    decide
  · intro w w_min hwmin hle
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      right
      dsimp only
      omega
    · intro w_h
      left
      dsimp only [SimpleLieType.dim]
      decide
    · intro q hq
      right
      dsimp only
      omega
  · intro k_τ hk
    refine ⟨?_, ?_⟩
    · intro w_s
      left
      dsimp only [SimpleLieType.dim]
      decide
    · intro q hq
      right
      dsimp only
      omega
  · intro G S X _ _ _ eqv heqv heqv_act f hf c hc htrans τ₁ τ₂ h1
    obtain ⟨g, hg⟩ := htrans τ₁ τ₂
    have h2 : eqv (g • f τ₁) (g • c) := heqv_act g (f τ₁) c h1
    rw [hf g τ₁, hg, hc g] at h2
    exact heqv.trans h1 (heqv.symm h2)

/-- Proved counterpart of `thm_5_grand_disjointness_and_nori`. -/
theorem thm_5_grand_disjointness_and_nori_proved
    (nori : RelativeNoriInput) :
    nori.trdeg_U0 = nori.dimG_U0 ∧
    nori.dimG_U0 = nori.dimS_Siegel + nori.dimS_Hilb + nori.dimS_Class + nori.dimG_1mot ∧
    nori.trdeg_C = nori.dimG_C ∧
    nori.dimG_L_M ≤ nori.trdeg_L_M := by
  have h1 : nori.trdeg_U0 = nori.dimG_U0 := by
    have := nori.h_fiber_upper
    have := nori.h_torsor_upper
    have := nori.h_disjoint_lower
    omega
  have h2 : nori.dimG_U0 = nori.dimS_Siegel + nori.dimS_Hilb + nori.dimS_Class + nori.dimG_1mot := by
    have := nori.h_fiber_upper
    have := nori.h_torsor_upper
    have := nori.h_disjoint_lower
    omega
  have h3 : nori.trdeg_C = nori.dimG_C := by
    have := nori.h_tower
    have := nori.h_C_upper
    have := nori.h_rel_upper
    have := nori.h_C_le_U0
    omega
  exact ⟨h1, h2, h3, nori.h_ll26c_reduction h3⟩

/-- Proved counterpart of `nonvacuity_all_hypotheses`. -/
theorem nonvacuity_all_hypotheses_proved :
    let kRat : Subfield (RatFunc ℚ) := (algebraMap ℚ (RatFunc ℚ)).fieldRange
    Nonempty SNCSuspensionInput ∧
    Nonempty InteriorCohomologyInput ∧
    Nonempty (F0OrbitInput (Multiplicative (ZMod 1)) Unit) ∧
    Nonempty (ReductiveIdealSystem 1) ∧
    Nonempty SiegelCollectionInput ∧
    (∃ inp : SiegelStdLInput (RatFunc ℚ) kRat,
      inp.κ = 20 ∧
      Nonempty (WanBoundsModel (RatFunc ℚ) kRat inp.t (peterssonQuadric inp.P) (2 * inp.κ - 3))) ∧
    Nonempty (HilbertAsaiInput 2) ∧
    Nonempty (SignedShimuraInput 2 (RatFunc ℚ) kRat) ∧
    Nonempty RelativeNoriInput := by
  intro kRat
  let t : RatFunc ℚ := RatFunc.X
  have ht_ne : t ≠ 0 := RatFunc.X_ne_zero
  -- Witness 1: SNCSuspensionInput
  have w_snc : Nonempty SNCSuspensionInput := ⟨⟨3, 1, 3, 4, 4, rfl, rfl⟩⟩
  -- Witness 2: InteriorCohomologyInput
  have w_int : Nonempty InteriorCohomologyInput :=
    ⟨⟨3, 34, 1, by omega, 1, by omega, 4, 1, rfl, 4, rfl⟩⟩
  -- Witness 3: F0OrbitInput
  have w_f0 : Nonempty (F0OrbitInput (Multiplicative (ZMod 1)) Unit) :=
    ⟨⟨fun _ => True, fun _ _ _ => trivial⟩⟩
  -- Witness 4: ReductiveIdealSystem 1
  have w_red : Nonempty (ReductiveIdealSystem 1) :=
    ⟨⟨fun _ => 10, Finset.univ, fun _ => Finset.mem_univ _, 1, le_rfl, le_rfl⟩⟩
  -- Witness 5: SiegelCollectionInput
  have w_siegel : Nonempty SiegelCollectionInput := by
    refine ⟨{
      s := 1
      hs := le_rfl
      R := 1
      hR := le_rfl
      weights := fun _ => kurokawa20Weight
      monodromyDim := fun _ => 11
      h_monodromy_from_goursat := fun _ _ => by simp [sp4_finrank_rat]
      mtDim := 11
      noriDim := 11
      trdeg := 11
      h_nori_le_exp := by simp [sp4_finrank_rat]
      h_oaim_lower := le_rfl
      h_nori_upper := le_rfl
      f0Sys := ⟨fun _ => 10, Finset.univ, fun _ => Finset.mem_univ _, 1, le_rfl, le_rfl⟩
      h_ideal_dims := fun _ => by simp [sp4_finrank_rat]
      h_mt_eq_f0 := by simp
    }⟩
  -- Witness 6: Simultaneous Kurokawa κ = 20, w = 37 SiegelStdLInput + WanBoundsModel over RatFunc ℚ
  let P20 : Matrix (Fin 4) (Fin 4) (RatFunc ℚ) := darbouxSpecMatrix t 1 1 1 1 37
  have hqP20 : peterssonQuadric P20 = 1 := by
    simp [P20, peterssonQuadric, darbouxSpecMatrix]
  have hA20 : (blockA P20).det = 1 := by
    simp [P20, blockA, darbouxSpecMatrix, Matrix.det_fin_two]
  have hC20 : (blockC P20).det = 1 := by
    simp [P20, blockC, darbouxSpecMatrix, Matrix.det_fin_two]
  have hminor20 :
      (P20 0 0 * P20 1 1 - P20 1 0 * P20 0 1) * (P20 2 0 * P20 3 3 - P20 3 0 * P20 2 3) -
      (P20 0 0 * P20 1 3 - P20 1 0 * P20 0 3) * (P20 2 0 * P20 3 1 - P20 3 0 * P20 2 1) =
        t ^ 37 := by
    simp [P20, darbouxSpecMatrix]
  let inp20 : SiegelStdLInput (RatFunc ℚ) kRat := {
    κ := 20
    hκ_ge := by omega
    hκ_even := ⟨10, rfl⟩
    t := t
    ht_ne := ht_ne
    P := P20
    hP_symp := by
      unfold IsGSp4
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P20, darbouxSpecMatrix, symplecticJ, Matrix.mul_apply, Fin.sum_univ_four]
    hP_symp_right := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P20, darbouxSpecMatrix, symplecticJ, Matrix.mul_apply, Fin.sum_univ_four]
    I_norm := t ^ (-74 : ℤ)
    N_norm := t ^ (-77 : ℤ)
    cPlusV := (t ^ 74)⁻¹
    cMinusV := (t ^ 74)⁻¹
    cPlusW := (t ^ 74)⁻¹ * t ^ 37
    cMinusW := (t ^ 74)⁻¹ * t ^ 37
    L_std := fun s => if 0 < s then t ^ (3 * s - 37) else t ^ (2 * s - 37)
    L_std_tw := fun m => t ^ (3 * (m : ℤ) - 37)
    hq_I := by
      rw [hqP20]
      refine algProp_of_eq one_ne_zero ?_
      change (1 : RatFunc ℚ) = t ^ 74 * t ^ (-74 : ℤ)
      rw [← zpow_natCast t 74, ← zpow_add₀ ht_ne]
      norm_num
    hI_N := by
      refine algProp_of_eq (zpow_ne_zero _ ht_ne) ?_
      rw [← zpow_natCast t 3, ← zpow_add₀ ht_ne]
      norm_num
    hcPlusV := by
      rw [hC20, mul_one]
      exact algProp_of_eq (inv_ne_zero (pow_ne_zero _ ht_ne)) rfl
    hcMinusV := by
      rw [hA20, mul_one]
      exact algProp_of_eq (inv_ne_zero (pow_ne_zero _ ht_ne)) rfl
    hcPlusW := by
      rw [hminor20]
      exact algProp_of_eq (mul_ne_zero (inv_ne_zero (pow_ne_zero _ ht_ne)) (pow_ne_zero _ ht_ne)) rfl
    hcMinusW :=
      algProp_of_eq (mul_ne_zero (inv_ne_zero (pow_ne_zero _ ht_ne)) (pow_ne_zero _ ht_ne)) rfl
    h_hpss := fun m hm => by
      have hpos : (0 : ℤ) < (m : ℤ) := by
        rcases hm with ⟨_, hge, _⟩
        omega
      simp only [hpos, ↓reduceIte]
      refine algProp_of_eq (zpow_ne_zero _ ht_ne) ?_
      rw [← zpow_natCast t (2 * 20 + 3 * m), ← zpow_add₀ ht_ne]
      congr 1
      push_cast
      ring
    h_hpss_tw := fun m _ => by
      refine algProp_of_eq (zpow_ne_zero _ ht_ne) ?_
      rw [← zpow_natCast t (2 * 20 + 3 * m), ← zpow_add₀ ht_ne]
      congr 1
      push_cast
      ring
    h_bocherer := fun m hm => by
      rcases hm with ⟨_, hge, _⟩
      have hpos : (0 : ℤ) < (m : ℤ) := by omega
      have hneg : ¬ ((0 : ℤ) < 1 - (m : ℤ)) := by omega
      simp only [hpos, hneg, ↓reduceIte]
      refine algProp_of_eq (zpow_ne_zero _ ht_ne) ?_
      rw [← zpow_add₀ ht_ne]
      congr 1
      ring
  }
  have w_wan20 : Nonempty (WanBoundsModel (RatFunc ℚ) kRat inp20.t (peterssonQuadric inp20.P) (2 * inp20.κ - 3)) := by
    refine ⟨{
      ht_ne := ht_ne
      hq_ne := by rw [hqP20]; exact one_ne_zero
      isEffective := fun z => 0 ≤ z.intDegree
      isExtended := fun _ => True
      wanDeg := fun z =>
        if 0 ≤ z.intDegree then ((1 + z.intDegree.toNat + 2 * 37 : ℕ) : WithTop ℕ) else ⊤
      eff_iff_lt_top := fun z => by
        by_cases hz : 0 ≤ z.intDegree
        · simp only [hz, ↓reduceIte]
          exact iff_of_true trivial (WithTop.coe_lt_top _)
        · simp only [hz, ↓reduceIte]
          exact iff_of_false not_false (lt_irrefl ⊤)
      eff_of_prop := fun h => by
        have hdeg := ratFunc_intDegree_of_algProp h
        simp [hdeg]
      ext_of_prop := fun _ => Iff.rfl
      deg_of_prop := fun h => by
        have hdeg := ratFunc_intDegree_of_algProp h
        simp [hdeg]
      monomial_ext := fun _ => trivial
      upper_realization := fun b => by
        have hdeg : (inp20.t ^ (b : ℤ) * peterssonQuadric inp20.P).intDegree = (b : ℤ) := by
          change (t ^ (b : ℤ) * peterssonQuadric P20).intDegree = (b : ℤ)
          rw [hqP20, mul_one]
          exact ratFunc_intDegree_X_zpow (b : ℤ)
        have hnonneg : 0 ≤ (b : ℤ) := Int.natCast_nonneg b
        rw [hdeg]
        simp only [hnonneg, ↓reduceIte, Int.toNat_natCast]
        change ((1 + b + 2 * 37 : ℕ) : WithTop ℕ) ≤ ((1 + b + 2 * (2 * 20 - 3) : ℕ) : WithTop ℕ)
        exact le_rfl
      lower_translation := fun b m hm => by
        have hdeg : (inp20.t ^ b * peterssonQuadric inp20.P).intDegree = b := by
          change (t ^ b * peterssonQuadric P20).intDegree = b
          rw [hqP20, mul_one]
          exact ratFunc_intDegree_X_zpow b
        rw [hdeg] at hm
        have hκ20 : inp20.κ = 20 := rfl
        by_cases hb : 0 ≤ b
        · simp only [hb, ↓reduceIte] at hm
          have hle : 1 + b.toNat + 2 * 37 ≤ m := WithTop.coe_le_coe.mp hm
          exact ⟨hb, by omega⟩
        · simp only [hb, ↓reduceIte] at hm
          exact absurd hm (not_le_of_gt (WithTop.coe_lt_top m))
    }⟩
  -- Witness 7: HilbertAsaiInput 2
  have w_hilb : Nonempty (HilbertAsaiInput 2) := by
    refine ⟨{
      wt := ⟨le_rfl, fun _ => 4, fun _ => by omega, fun _ _ => rfl⟩
      R_hilb := 2
      hR_pos := by omega
      fixedDeg := 1
      hfixed_pos := le_rfl
      monodromyDim := fun _ => 7
      h_monodromy := fun _ _ => by simp [sl2_finrank_eq ℚ]
      trdeg := 7
      h_oaim_lower := le_rfl
      noriDim := 7
      h_trdeg_le_nori := le_rfl
      f0Sys := ⟨fun _ => 3, Finset.univ, fun _ => Finset.mem_univ _, 1, le_rfl, le_rfl⟩
      h_ideal_dims := fun _ => by simp [sl2_finrank_eq ℚ]
      mtDim := 7
      h_mt_eq_f0 := by simp
    }⟩
  -- Witness 8: SignedShimuraInput 2 (RatFunc ℚ) kRat
  have w_shimura : Nonempty (SignedShimuraInput 2 (RatFunc ℚ) kRat) := by
    refine ⟨{
      hd := le_rfl
      κ := 4
      hκ_ge := le_rfl
      hκ_even := ⟨2, rfl⟩
      t := t
      ht_ne := ht_ne
      alpha := fun _ => 1
      h_alpha_ne := fun _ => one_ne_zero
      shimuraU := fun _ => t ^ (-6 : ℤ)
      delta := fun _ => 1
      h_bsw_bridge := fun _ => by
        refine algProp_of_eq one_ne_zero ?_
        change (1 : RatFunc ℚ) = t ^ 6 * t ^ (-6 : ℤ)
        rw [← zpow_natCast t 6, ← zpow_add₀ ht_ne]
        norm_num
      L_hilb := fun _ m => t ^ (2 * (m : ℤ) - 6)
      h_top_ne_zero := fun _ => zpow_ne_zero _ ht_ne
      h_shimura_L := fun _ m _ _ _ => by
        refine algProp_of_eq (zpow_ne_zero _ ht_ne) ?_
        rw [← zpow_natCast t (2 * m), ← zpow_add₀ ht_ne]
        have hexp : (2 * (m : ℤ) - 6 : ℤ) = ((2 * m : ℕ) : ℤ) + (-6 : ℤ) := by
          push_cast
          ring
        rw [hexp]
      isEffective := fun z => 0 ≤ z.intDegree
      wanDeg := fun z =>
        if 0 ≤ z.intDegree then ((1 + z.intDegree.toNat + 6 : ℕ) : WithTop ℕ) else ⊤
      eff_iff_lt_top := fun z => by
        by_cases hz : 0 ≤ z.intDegree
        · simp only [hz, ↓reduceIte]
          exact iff_of_true trivial (WithTop.coe_lt_top _)
        · simp only [hz, ↓reduceIte]
          exact iff_of_false not_false (lt_irrefl ⊤)
      eff_of_prop := fun h => by
        have hdeg := ratFunc_intDegree_of_algProp h
        simp [hdeg]
      deg_of_prop := fun h => by
        have hdeg := ratFunc_intDegree_of_algProp h
        simp [hdeg]
      alpha_upper := fun _ => by
        simp [RatFunc.intDegree_one]
      alpha_lower := fun _ b m hm => by
        have hdeg : (t ^ b * (1 : RatFunc ℚ)).intDegree = b := by
          rw [mul_one]
          exact ratFunc_intDegree_X_zpow b
        rw [hdeg] at hm
        by_cases hb : 0 ≤ b
        · simp only [hb, ↓reduceIte] at hm
          have hle : 1 + b.toNat + 6 ≤ m := WithTop.coe_le_coe.mp hm
          exact ⟨hb, by omega⟩
        · simp only [hb, ↓reduceIte] at hm
          exact absurd hm (not_le_of_gt (WithTop.coe_lt_top m))
    }⟩
  -- Witness 9: RelativeNoriInput
  have w_nori : Nonempty RelativeNoriInput :=
    ⟨{
      dimS_Siegel := 10
      dimS_Hilb := 6
      dimS_Class := 3
      dimG_1mot := 1
      trdeg_U0 := 20
      dimG_U0 := 20
      h_fiber_upper := le_rfl
      h_torsor_upper := le_rfl
      h_disjoint_lower := le_rfl
      trdeg_C := 10
      trdeg_rel := 10
      dimG_C := 10
      h_tower := rfl
      h_C_upper := le_rfl
      h_rel_upper := le_rfl
      h_C_le_U0 := by omega
      trdeg_L_M := 10
      dimG_L_M := 10
      h_ll26c_reduction := fun _ => le_rfl
    }⟩
  exact ⟨w_snc, w_int, w_f0, w_red, w_siegel, ⟨inp20, rfl, w_wan20⟩, w_hilb, w_shimura, w_nori⟩

end SiegelHilbert118
end
end
