/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import SiegelHilbert118.Defs.Basic
public import SiegelHilbert118.Defs.Hypotheses
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-! # Proofs for Sections 2--3: Compatible Presentations and All-Prime $\mathrm{GSp}_4$ Monodromy

Proofs for all 14 declarations of Sections 2--3:
- `prop_2_1_snc_suspension_proved`
- `prop_2_2_interior_cohomology_proved`
- `prop_2_3_symplectic_pairing_proved`
- `prop_2_4_f0_normality_proved`
- `sp4_finrank_proved`
- `even_lagrangian_obstruction_proved`
- `centralizer_double_transposition_d8_proved`
- `sl2_prod_no_alternating_form_proved`
- `sym3_phi_embedding_rigidity_proved`
- `inner_twist_orbit_count_proved`
- `prop_3_1_single_siegel_monodromy_proved`
- `prop_3_2_multi_siegel_monodromy_proved`
- `prop_3_3_gl4_to_sp4_lift_proved`
- `thm_1_siegel_mt_gpc_proved` -/

@[expose] public section
noncomputable section

namespace SiegelHilbert118

open Matrix Finset

/-! ### Proposition 2.1, Proposition 2.2, Proposition 2.3, Proposition 2.4 -/

theorem prop_2_1_snc_suspension_proved
    (inp : SNCSuspensionInput)
    (r q h : ℕ)
    (hrq_a : r + q ≤ inp.a) (hrq_n : r + q ≤ inp.n)
    (hh_stratum : h ≤ inp.a - r - q ∧ h ≤ inp.n - r - q) :
    inp.suspended_dim = inp.n + inp.c ∧
    inp.suspended_deg = inp.a + inp.c ∧
    q ≤ h + q ∧ h + q ≤ inp.a - r ∧ h + q ≤ inp.n - r ∧
    h + q ≤ inp.a ∧ h + q ≤ inp.n := by
  refine ⟨inp.hdim, inp.hdeg, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem prop_2_2_interior_cohomology_proved
    (wt : SiegelWeight)
    (inp : InteriorCohomologyInput)
    (hdS : inp.d_S = 3) (hq : inp.q_rel = wt.k₁ + wt.k₂ - 6) (hrank : inp.blockRank = 4) :
    inp.d_S + inp.q_rel = wt.w ∧
    inp.totalQDim = 4 * inp.coeffDeg ∧
    inp.dim_W_top ^ 2 = inp.mult * inp.mult := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 := wt.hk₂; have h2 := wt.hk₁
    unfold SiegelWeight.w; omega
  · rw [inp.htotal, hrank]
  · rw [inp.hW_top, sq]

theorem prop_2_3_symplectic_pairing_proved
    (K : Type*) [Field K] (hchar : (2 : K) ≠ 0) :
    (bettiFInf K).transpose * symplecticJ K * bettiFInf K = -(symplecticJ K) ∧
    (∀ x y : Fin 4 → K,
      bettiFInf K *ᵥ x = x → bettiFInf K *ᵥ y = y →
      dotProduct x (symplecticJ K *ᵥ y) = 0) ∧
    (∀ x y : Fin 4 → K,
      bettiFInf K *ᵥ x = -x → bettiFInf K *ᵥ y = -y →
      dotProduct x (symplecticJ K *ᵥ y) = 0) ∧
    (∀ v : Fin 4 → K, ∃ v_p v_m : Fin 4 → K,
      v = v_p + v_m ∧ bettiFInf K *ᵥ v_p = v_p ∧ bettiFInf K *ᵥ v_m = -v_m) := by
  have hmul : (bettiFInf K).transpose * symplecticJ K * bettiFInf K = -(symplecticJ K) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bettiFInf, symplecticJ, Matrix.mul_apply, Fin.sum_univ_four]
  refine ⟨hmul, ?_, ?_, ?_⟩
  · intro x y hx hy
    have h2 : ∀ z : Fin 4 → K, bettiFInf K *ᵥ z = z → z 2 = 0 ∧ z 3 = 0 := by
      intro z hz
      have h2' := congr_fun hz 2
      have h3' := congr_fun hz 3
      simp [bettiFInf, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h2' h3'
      constructor
      · have : (2 : K) * z 2 = 0 := by linear_combination -h2'
        exact (mul_eq_zero.mp this).resolve_left hchar
      · have : (2 : K) * z 3 = 0 := by linear_combination -h3'
        exact (mul_eq_zero.mp this).resolve_left hchar
    obtain ⟨hx2, hx3⟩ := h2 x hx
    obtain ⟨hy2, hy3⟩ := h2 y hy
    simp [symplecticJ, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hx2, hx3, hy2, hy3]
  · intro x y hx hy
    have h01 : ∀ z : Fin 4 → K, bettiFInf K *ᵥ z = -z → z 0 = 0 ∧ z 1 = 0 := by
      intro z hz
      have h0' := congr_fun hz 0
      have h1' := congr_fun hz 1
      simp [bettiFInf, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0' h1'
      constructor
      · have : (2 : K) * z 0 = 0 := by linear_combination h0'
        exact (mul_eq_zero.mp this).resolve_left hchar
      · have : (2 : K) * z 1 = 0 := by linear_combination h1'
        exact (mul_eq_zero.mp this).resolve_left hchar
    obtain ⟨hx0, hx1⟩ := h01 x hx
    obtain ⟨hy0, hy1⟩ := h01 y hy
    simp [symplecticJ, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hx0, hx1, hy0, hy1]
  · intro v
    refine ⟨![v 0, v 1, 0, 0], ![0, 0, v 2, v 3], ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp
    · ext i; fin_cases i <;> simp [bettiFInf, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · ext i; fin_cases i <;> simp [bettiFInf, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem prop_2_4_f0_normality_proved
    {G T : Type*} [Group G] [MulAction G T]
    (orb : F0OrbitInput G T)
    {R : ℕ} (sys : ReductiveIdealSystem R) :
    (∀ g h : G,
      (∀ v : T, orb.isHodge v → h • v = v) →
      (∀ v : T, orb.isHodge v → (g * h * g⁻¹) • v = v)) ∧
    sys.mtIdeals = Finset.univ ∧
    sys.mtTorusDim = 1 ∧
    sys.mtTorusDim + ∑ j ∈ sys.mtIdeals, sys.idealDim j = 1 + ∑ j : Fin R, sys.idealDim j := by
  have huniv : sys.mtIdeals = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr sys.hodge_nontrivial_ideal
  have htorus : sys.mtTorusDim = 1 :=
    le_antisymm sys.hTorus_le sys.hodge_nontrivial_torus
  refine ⟨?_, huniv, htorus, ?_⟩
  · intro g h hh v hv
    have hgv : orb.isHodge (g⁻¹ • v) := orb.orbit_preserves_hodge g⁻¹ v hv
    rw [mul_assoc, mul_smul, mul_smul, hh (g⁻¹ • v) hgv, smul_inv_smul]
  · rw [huniv, htorus]

/-! ### Lie Algebra Dimensions: $\dim \mathfrak{sp}_4 = 10$ and $\dim \mathfrak{gsp}_4 = 11$ -/

private def sp4CoordEquiv (K : Type*) [Field K] :
    sp4LieSubmodule K ≃ₗ[K] (Fin 10 → K) where
  toFun X :=
    ![X.1 0 0, X.1 0 1, X.1 1 0, X.1 1 1,
      X.1 0 2, X.1 0 3, X.1 1 3,
      X.1 2 0, X.1 2 1, X.1 3 1]
  map_add' X Y := by ext i; fin_cases i <;> rfl
  map_smul' c X := by ext i; fin_cases i <;> rfl
  invFun v :=
    ⟨!![ v 0,  v 1,  v 4,  v 5;
         v 2,  v 3,  v 5,  v 6;
         v 7,  v 8, -v 0, -v 2;
         v 8,  v 9, -v 1, -v 3], by
      change _ * symplecticJ K + symplecticJ K * _ = 0
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [symplecticJ, Matrix.mul_apply, Fin.sum_univ_four]⟩
  left_inv X := by
    apply Subtype.ext
    have hX : X.1.transpose * symplecticJ K + symplecticJ K * X.1 = 0 := X.2
    have hentry : ∀ i j : Fin 4, (X.1.transpose * symplecticJ K + symplecticJ K * X.1) i j = 0 :=
      fun i j => congr_fun (congr_fun hX i) j
    have h02 := hentry 0 2; have h03 := hentry 0 3
    have h12 := hentry 1 2; have h13 := hentry 1 3
    have h23 := hentry 2 3; have h01 := hentry 0 1
    simp [symplecticJ, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four] at h02 h03 h12 h13 h23 h01
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination -h23
    · linear_combination -h02
    · linear_combination -h03
    · linear_combination h01
    · linear_combination -h12
    · linear_combination -h13
  right_inv v := by
    ext i; fin_cases i <;> simp

private lemma gsp4_invFun_mem (K : Type*) [Field K] (v : Fin 11 → K) :
    !![ v 0,  v 1,        v 4,        v 5;
        v 2,  v 3,        v 5,        v 6;
        v 7,  v 8, v 10 - v 0,      -v 2;
        v 8,  v 9,       -v 1, v 10 - v 3] ∈ gsp4LieSubmodule K := by
  refine ⟨v 10, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symplecticJ, Matrix.mul_apply, Fin.sum_univ_four]
  all_goals ring

private lemma gsp4_left_inv (K : Type*) [Field K] (X : gsp4LieSubmodule K) :
    !![ X.1 0 0, X.1 0 1, X.1 0 2, X.1 0 3;
        X.1 1 0, X.1 1 1, X.1 0 3, X.1 1 3;
        X.1 2 0, X.1 2 1, (X.1 0 0 + X.1 2 2) - X.1 0 0, -X.1 1 0;
        X.1 2 1, X.1 3 1, -X.1 0 1, (X.1 0 0 + X.1 2 2) - X.1 1 1] = X.1 := by
  obtain ⟨c, hX⟩ := X.2
  have hentry : ∀ i j : Fin 4,
      (X.1.transpose * symplecticJ K + symplecticJ K * X.1) i j = (c • symplecticJ K) i j :=
    fun i j => congr_fun (congr_fun hX i) j
  have h02 := hentry 0 2; have h03 := hentry 0 3
  have h12 := hentry 1 2; have h13 := hentry 1 3
  have h23 := hentry 2 3; have h01 := hentry 0 1
  simp [symplecticJ, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four] at h02 h03 h12 h13 h23 h01
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination -h23
  · linear_combination -h03
  · linear_combination h01
  · linear_combination -h12
  · linear_combination h02 - h13

private def gsp4CoordEquiv (K : Type*) [Field K] :
    gsp4LieSubmodule K ≃ₗ[K] (Fin 11 → K) where
  toFun X :=
    ![X.1 0 0, X.1 0 1, X.1 1 0, X.1 1 1,
      X.1 0 2, X.1 0 3, X.1 1 3,
      X.1 2 0, X.1 2 1, X.1 3 1,
      X.1 0 0 + X.1 2 2]
  map_add' X Y := by ext i; fin_cases i <;> simp; ring
  map_smul' c X := by ext i; fin_cases i <;> simp; ring
  invFun v :=
    ⟨!![ v 0,  v 1,        v 4,        v 5;
         v 2,  v 3,        v 5,        v 6;
         v 7,  v 8, v 10 - v 0,      -v 2;
         v 8,  v 9,       -v 1, v 10 - v 3], gsp4_invFun_mem K v⟩
  left_inv X := Subtype.ext (gsp4_left_inv K X)
  right_inv v := by
    ext i; fin_cases i <;> simp

theorem sp4_finrank_proved
    (K : Type*) [Field K] (_hchar : (2 : K) ≠ 0) :
    Module.finrank K (sp4LieSubmodule K) = 10 ∧
    Module.finrank K (gsp4LieSubmodule K) = 11 := by
  constructor
  · rw [(sp4CoordEquiv K).finrank_eq, Module.finrank_fin_fun]
  · rw [(gsp4CoordEquiv K).finrank_eq, Module.finrank_fin_fun]

/-! ### Proposition 3.1 Steps 1--2: Even-Lagrangian Obstruction -/

theorem even_lagrangian_obstruction_proved (wt : SiegelWeight) :
    (0 < wt.k₂ - 2 ∧ wt.k₂ - 2 < wt.k₁ - 1 ∧ wt.k₁ - 1 < wt.w) ∧
    (∀ i : Fin 4, 2 * wt.htIndices i ≠ wt.w) ∧
    (∀ i j : Fin 4, i ≠ j → wt.htIndices i + wt.htIndices j = wt.w →
      wt.w - wt.htIndices i = wt.htIndices j ∧ wt.w - wt.htIndices j = wt.htIndices i) := by
  have h1 := wt.hk₂
  have h2 := wt.hk₁
  refine ⟨?_, ?_, ?_⟩
  · unfold SiegelWeight.w; omega
  · intro i
    fin_cases i <;> simp [SiegelWeight.htIndices, SiegelWeight.w] <;> omega
  · intro i j _ hij
    omega

/-! ### Proposition 3.1 Step 3: $C_{S_4}((0\ 1)(2\ 3)) \simeq D_8$ and Index-$2$ Block Stabilizer -/

private def rotD8 : Equiv.Perm (Fin 4) :=
  Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 * Equiv.swap 0 1

private def refD8 : Equiv.Perm (Fin 4) :=
  Equiv.swap (0 : Fin 4) 1

private lemma rotD8_mem : rotD8 ∈ centralizerDoubleTransp := by
  rw [centralizerDoubleTransp, Subgroup.mem_centralizer_iff]
  intro g hg
  simp only [Set.mem_singleton_iff] at hg
  subst hg
  decide

private lemma refD8_mem : refD8 ∈ centralizerDoubleTransp := by
  rw [centralizerDoubleTransp, Subgroup.mem_centralizer_iff]
  intro g hg
  simp only [Set.mem_singleton_iff] at hg
  subst hg
  decide

private def d8ToCentFun : DihedralGroup 4 → centralizerDoubleTransp
  | .r i => ⟨rotD8 ^ i.val, Subgroup.pow_mem _ rotD8_mem _⟩
  | .sr i => ⟨refD8 * rotD8 ^ i.val, Subgroup.mul_mem _ refD8_mem (Subgroup.pow_mem _ rotD8_mem _)⟩

private lemma d8ToCent_mul (a b : DihedralGroup 4) :
    d8ToCentFun (a * b) = d8ToCentFun a * d8ToCentFun b := by
  apply Subtype.ext
  cases a with
  | r i =>
    cases b with
    | r j => fin_cases i <;> fin_cases j <;> decide
    | sr j => fin_cases i <;> fin_cases j <;> decide
  | sr i =>
    cases b with
    | r j => fin_cases i <;> fin_cases j <;> decide
    | sr j => fin_cases i <;> fin_cases j <;> decide

private lemma d8ToCent_bijective : Function.Bijective d8ToCentFun := by
  constructor
  · intro a b hab
    have hval : (d8ToCentFun a : Equiv.Perm (Fin 4)) = (d8ToCentFun b : Equiv.Perm (Fin 4)) :=
      congrArg Subtype.val hab
    cases a with
    | r i =>
      cases b with
      | r j => fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hval (by decide)
      | sr j => fin_cases i <;> fin_cases j <;> exact absurd hval (by decide)
    | sr i =>
      cases b with
      | r j => fin_cases i <;> fin_cases j <;> exact absurd hval (by decide)
      | sr j => fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hval (by decide)
  · intro ⟨σ, hσ⟩
    have hcomm : doubleTransposition * σ = σ * doubleTransposition := by
      rw [centralizerDoubleTransp, Subgroup.mem_centralizer_iff] at hσ
      exact hσ doubleTransposition (Set.mem_singleton _)
    have hex : ∃ a : DihedralGroup 4, (d8ToCentFun a : Equiv.Perm (Fin 4)) = σ := by
      clear hσ
      revert σ hcomm
      decide
    obtain ⟨a, ha⟩ := hex
    exact ⟨a, Subtype.ext ha⟩

private def d8MulEquivCent : DihedralGroup 4 ≃* centralizerDoubleTransp :=
  MulEquiv.ofBijective
    ({ toFun := d8ToCentFun
       map_one' := Subtype.ext (by decide)
       map_mul' := d8ToCent_mul } : DihedralGroup 4 →* centralizerDoubleTransp)
    d8ToCent_bijective

theorem centralizer_double_transposition_d8_proved :
    doubleTransposition ^ 2 = 1 ∧
    (∀ x : Fin 4, doubleTransposition x ≠ x) ∧
    Nat.card centralizerDoubleTransp = 8 ∧
    Nonempty (centralizerDoubleTransp ≃* DihedralGroup 4) ∧
    (∀ σ ∈ centralizerDoubleTransp, PreservesTwoBlockPartition σ) ∧
    (∀ Γ : Subgroup (Equiv.Perm (Fin 4)),
      Γ ≤ centralizerDoubleTransp →
      (∀ x y : Fin 4, ∃ g ∈ Γ, g x = y) →
      ∃ H : Subgroup Γ, H.index = 2 ∧ ∀ g ∈ H, block01.image (g : Equiv.Perm (Fin 4)) = block01) := by
  have hpres : ∀ σ ∈ centralizerDoubleTransp, PreservesTwoBlockPartition σ := by
    intro σ hσ
    have hcomm : doubleTransposition * σ = σ * doubleTransposition := by
      rw [centralizerDoubleTransp, Subgroup.mem_centralizer_iff] at hσ
      exact hσ doubleTransposition (Set.mem_singleton _)
    unfold PreservesTwoBlockPartition
    clear hσ
    revert σ hcomm
    decide
  refine ⟨by decide, by decide, ?_, ⟨d8MulEquivCent.symm⟩, hpres, ?_⟩
  · rw [← Nat.card_congr d8MulEquivCent.toEquiv]
    simp [Nat.card_eq_fintype_card, DihedralGroup.card]
  · intro Γ hΓ htrans
    have hblock_ne : block01 ≠ block23 := by decide
    let ψ : Γ →* Multiplicative (ZMod 2) :=
      { toFun := fun g =>
          if block01.image (g : Equiv.Perm (Fin 4)) = block01 then
            Multiplicative.ofAdd (0 : ZMod 2)
          else
            Multiplicative.ofAdd (1 : ZMod 2)
        map_one' := by simp
        map_mul' := by
          intro g₁ g₂
          have hp₁ := hpres g₁.1 (hΓ g₁.2)
          have hp₂ := hpres g₂.1 (hΓ g₂.2)
          have himg : block01.image ((g₁ * g₂ : Γ) : Equiv.Perm (Fin 4)) =
              (block01.image (g₂ : Equiv.Perm (Fin 4))).image (g₁ : Equiv.Perm (Fin 4)) := by
            ext x
            simp [Finset.mem_image]
          have h12 : block01.image (⇑(g₁ : Equiv.Perm (Fin 4)) ∘ ⇑(g₂ : Equiv.Perm (Fin 4))) =
              (block01.image (g₂ : Equiv.Perm (Fin 4))).image (g₁ : Equiv.Perm (Fin 4)) := by
            rw [← Finset.image_image]
          rcases hp₁ with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
          rcases hp₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;>
          simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, h12, h1a, h1b, h2a,
            hblock_ne.symm, ↓reduceIte, ← ofAdd_add] <;> decide }
    have hsurj : Function.Surjective ψ := by
      intro u
      rcases (by
        have h : u = Multiplicative.ofAdd (0 : ZMod 2) ∨ u = Multiplicative.ofAdd (1 : ZMod 2) := by
          obtain ⟨a, rfl⟩ : ∃ a : ZMod 2, Multiplicative.ofAdd a = u := ⟨Multiplicative.toAdd u, rfl⟩
          fin_cases a <;> [left; right] <;> rfl
        exact h) with rfl | rfl
      · exact ⟨1, map_one ψ⟩
      · obtain ⟨g, hg, hg0⟩ := htrans 0 2
        refine ⟨⟨g, hg⟩, ?_⟩
        have hnot : block01.image g ≠ block01 := by
          intro heq
          have h2mem : (2 : Fin 4) ∈ block01 := by
            rw [← heq]
            exact Finset.mem_image.mpr ⟨0, by decide, hg0⟩
          exact absurd h2mem (by decide)
        simp [ψ, hnot]
    refine ⟨ψ.ker, ?_, ?_⟩
    · rw [Subgroup.index]
      have heq := QuotientGroup.quotientKerEquivOfSurjective ψ hsurj
      rw [Nat.card_congr heq.toEquiv, Nat.card_eq_fintype_card]
      decide
    · intro g hg
      rw [MonoidHom.mem_ker] at hg
      by_contra hne
      simp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk, hne, ↓reduceIte] at hg
      exact absurd hg (by decide)

/-! ### Proposition 3.1 Step 4: $\mathrm{SL}_2 \times \mathrm{SL}_2$ Alternating-Form Obstruction & $\operatorname{Sym}^3$ Rigidity -/

theorem sl2_prod_no_alternating_form_proved
    (K : Type*) [Field K] (hchar : (2 : K) ≠ 0) :
    (∀ B : Matrix (Fin 4) (Fin 4) K,
      B.transpose = -B →
      (∀ A C : Matrix (Fin 2) (Fin 2) K, A.det = 1 → C.det = 1 →
        (kronecker2x2 A C).transpose * B * kronecker2x2 A C = B) →
      B = 0) ∧
    (so4FormS K).transpose = so4FormS K ∧
    (so4FormS K).det = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro B hskew hinv
    have hdiag : ∀ i : Fin 4, B i i = 0 := by
      intro i
      have hi := congr_fun (congr_fun hskew i) i
      simp at hi
      have : (2 : K) * B i i = 0 := by linear_combination hi
      exact (mul_eq_zero.mp this).resolve_left hchar
    have hsym : ∀ i j : Fin 4, B j i = -B i j := fun i j => congr_fun (congr_fun hskew i) j
    let I2 : Matrix (Fin 2) (Fin 2) K := !![1, 0; 0, 1]
    let E1 : Matrix (Fin 2) (Fin 2) K := !![1, 1; 0, 1]
    let E2 : Matrix (Fin 2) (Fin 2) K := !![1, 0; 1, 1]
    have hI2 : I2.det = 1 := by simp [I2, Matrix.det_fin_two]
    have hE1 : E1.det = 1 := by simp [E1, Matrix.det_fin_two]
    have hE2 : E2.det = 1 := by simp [E2, Matrix.det_fin_two]
    have hA1 := hinv E1 I2 hE1 hI2
    have hA2 := hinv E2 I2 hE2 hI2
    have hC1 := hinv I2 E1 hI2 hE1
    have hC2 := hinv I2 E2 hI2 hE2
    have eA1_03 := congr_fun (congr_fun hA1 0) 3
    have eA1_23 := congr_fun (congr_fun hA1 2) 3
    have eA2_12 := congr_fun (congr_fun hA2 1) 2
    have eC1_03 := congr_fun (congr_fun hC1 0) 3
    have eC1_13 := congr_fun (congr_fun hC1 1) 3
    have eC2_12 := congr_fun (congr_fun hC2 1) 2
    simp [kronecker2x2, E1, E2, I2, Matrix.mul_apply, Fin.sum_univ_four] at eA1_03 eA1_23 eA2_12 eC1_03 eC1_13 eC2_12
    have hb01 : B 0 1 = 0 := by linear_combination eA1_03
    have hb02 : B 0 2 = 0 := by linear_combination eC1_03
    have hb13 : B 1 3 = 0 := by linear_combination eC2_12
    have hb23 : B 2 3 = 0 := by
      have h32 : B 3 2 = -B 2 3 := hsym 2 3
      linear_combination h32 - eA2_12
    have hsum1 : B 0 3 + B 2 1 = 0 := by linear_combination eA1_23 - hb01
    have hsum2 : B 0 3 + B 1 2 = 0 := by linear_combination eC1_13 - hb02
    have h21 : B 2 1 = -B 1 2 := hsym 1 2
    have hb03 : B 0 3 = 0 := by
      have h2b : (2 : K) * B 0 3 = 0 := by linear_combination hsum1 + hsum2 - h21
      exact (mul_eq_zero.mp h2b).resolve_left hchar
    have hb12 : B 1 2 = 0 := by linear_combination hsum2 - hb03
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Matrix.zero_apply]
    · exact hdiag 0
    · exact hb01
    · exact hb02
    · exact hb03
    · change B 1 0 = 0; rw [hsym 0 1, hb01, neg_zero]
    · exact hdiag 1
    · exact hb12
    · exact hb13
    · change B 2 0 = 0; rw [hsym 0 2, hb02, neg_zero]
    · change B 2 1 = 0; rw [hsym 1 2, hb12, neg_zero]
    · exact hdiag 2
    · exact hb23
    · change B 3 0 = 0; rw [hsym 0 3, hb03, neg_zero]
    · change B 3 1 = 0; rw [hsym 1 3, hb13, neg_zero]
    · change B 3 2 = 0; rw [hsym 2 3, hb23, neg_zero]
    · exact hdiag 3
  · ext i j; fin_cases i <;> fin_cases j <;> simp [so4FormS]
  · simp [so4FormS, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
      Fin.succAbove]; ring

private lemma sym3Matrix_mul {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) :
    sym3Matrix (A * B) = sym3Matrix A * sym3Matrix B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sym3Matrix, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring

private lemma sym3Matrix_symp {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    (sym3Matrix A).transpose * sym3J R * sym3Matrix A = (A.det ^ 3) • sym3J R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sym3Matrix, sym3J, Matrix.mul_apply, Fin.sum_univ_four, Matrix.det_fin_two] <;> ring

theorem sym3_phi_embedding_rigidity_proved
    (K : Type*) [Field K] (_h2 : (2 : K) ≠ 0) (_h3 : (3 : K) ≠ 0) :
    sym3Phi (1 : Matrix (Fin 2) (Fin 2) K) = 1 ∧
    (∀ A B : Matrix (Fin 2) (Fin 2) K, A.det ≠ 0 → B.det ≠ 0 →
      sym3Phi (A * B) = sym3Phi A * sym3Phi B) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) K, A.det ≠ 0 →
      (sym3Phi A).transpose * sym3J K * sym3Phi A = A.det • sym3J K) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) K, A.det ≠ 0 → sym3Phi A = 1 → A = 1) ∧
    (∀ wt : SiegelWeight,
      (wt.k₂ - 2) - 0 = (wt.k₁ - 1) - (wt.k₂ - 2) → wt.k₁ = 2 * wt.k₂ - 3) ∧
    (∀ κ : ℕ, 4 ≤ κ → κ ≠ 2 * κ - 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [sym3Phi, sym3Matrix]
  · intro A B _ _
    simp only [sym3Phi, Matrix.det_mul, _root_.mul_inv_rev, sym3Matrix_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, mul_comm B.det⁻¹ A.det⁻¹]
  · intro A hA
    calc
      (sym3Phi A).transpose * sym3J K * sym3Phi A
        = (A.det⁻¹ * A.det⁻¹) • ((sym3Matrix A).transpose * sym3J K * sym3Matrix A) := by
            simp only [sym3Phi, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = (A.det⁻¹ * A.det⁻¹ * A.det ^ 3) • sym3J K := by
            rw [sym3Matrix_symp, smul_smul]
      _ = A.det • sym3J K := by
            congr 1; field_simp [hA]
  · intro A hA hphi
    have hmat : sym3Matrix A = A.det • (1 : Matrix (Fin 4) (Fin 4) K) := by
      have h1 := congrArg (fun M => A.det • M) hphi
      simpa [sym3Phi, smul_smul, mul_inv_cancel₀ hA] using h1
    have e03 := congr_fun (congr_fun hmat 0) 3
    have e30 := congr_fun (congr_fun hmat 3) 0
    have e00 := congr_fun (congr_fun hmat 0) 0
    have e11 := congr_fun (congr_fun hmat 1) 1
    simp [sym3Matrix, Matrix.det_fin_two] at e03 e30 e00 e11
    have hb : A 0 1 = 0 := e03
    have hc : A 1 0 = 0 := e30
    rw [hb, hc] at e00 e11
    simp only [mul_zero, sub_zero, add_zero] at e00 e11
    have hdet : A 0 0 * A 1 1 ≠ 0 := by
      rw [Matrix.det_fin_two, hb, hc] at hA
      simpa using hA
    have ha0 : A 0 0 ≠ 0 := left_ne_zero_of_mul hdet
    have hd0 : A 1 1 ≠ 0 := right_ne_zero_of_mul hdet
    have ha1 : A 0 0 = 1 := by
      have h2 : A 0 0 * (A 0 0 - 1) * A 1 1 = 0 := by linear_combination e11
      have h3 : A 0 0 * (A 0 0 - 1) = 0 := (mul_eq_zero.mp h2).resolve_right hd0
      exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left ha0)
    have hd1 : A 1 1 = 1 := by
      rw [ha1] at e00
      simpa using e00.symm
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha1, hb, hc, hd1]
  · intro wt h
    have h1 := wt.hk₂; have h2 := wt.hk₁; omega
  · intro κ hκ; omega

/-! ### Inner-Twist Free Action Orbit Count (§3.3, §6.2) -/

theorem inner_twist_orbit_count_proved
    {Γ S : Type*} [Group Γ] [Fintype Γ] [Fintype S] [MulAction Γ S]
    (hfree : ∀ (g : Γ) (x : S), g • x = x → g = 1) :
    Fintype.card Γ * Nat.card (Quotient (MulAction.orbitRel Γ S)) = Fintype.card S := by
  classical
  let _ : Fintype (Quotient (MulAction.orbitRel Γ S)) := Quotient.fintype (MulAction.orbitRel Γ S)
  rw [Nat.card_eq_fintype_card]
  have hfiber : ∀ q : Quotient (MulAction.orbitRel Γ S),
      Fintype.card {x : S // Quotient.mk (MulAction.orbitRel Γ S) x = q} = Fintype.card Γ := by
    intro q
    induction q using Quotient.ind with
    | _ x₀ =>
      have hex_of : ∀ {x : S},
          Quotient.mk (MulAction.orbitRel Γ S) x = Quotient.mk (MulAction.orbitRel Γ S) x₀ →
          ∃ g : Γ, g • x₀ = x := by
        intro x hx
        exact (MulAction.orbitRel_apply.mp (Quotient.exact hx))
      have heq : {x : S // Quotient.mk (MulAction.orbitRel Γ S) x =
          Quotient.mk (MulAction.orbitRel Γ S) x₀} ≃ Γ :=
        { toFun := fun ⟨x, hx⟩ =>
            Classical.choose (hex_of hx)
          invFun := fun g =>
            ⟨g • x₀, Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩)⟩
          left_inv := by
            rintro ⟨x, hx⟩
            apply Subtype.ext
            exact Classical.choose_spec (hex_of hx)
          right_inv := by
            intro g
            dsimp only
            have hq : Quotient.mk (MulAction.orbitRel Γ S) (g • x₀) =
                Quotient.mk (MulAction.orbitRel Γ S) x₀ :=
              Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩)
            set c : Γ := Classical.choose (hex_of hq)
            have hspec : c • x₀ = g • x₀ := Classical.choose_spec (hex_of hq)
            have hinv : (c⁻¹ * g) • x₀ = x₀ := by
              rw [mul_smul, ← hspec, inv_smul_smul]
            exact inv_mul_eq_one.mp (hfree _ x₀ hinv) }
      exact Fintype.card_congr heq
  have htot := Fintype.card_sigma (α := fun q : Quotient (MulAction.orbitRel Γ S) =>
    {x : S // Quotient.mk (MulAction.orbitRel Γ S) x = q})
  have heqS : (Σ q : Quotient (MulAction.orbitRel Γ S),
      {x : S // Quotient.mk (MulAction.orbitRel Γ S) x = q}) ≃ S :=
    Equiv.sigmaFiberEquiv (Quotient.mk (MulAction.orbitRel Γ S))
  rw [Fintype.card_congr heqS] at htot
  simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul] at htot
  linarith

/-! ### Propositions 3.1--3.3 and Theorem 1 -/

theorem prop_3_1_single_siegel_monodromy_proved
    (inp : SiegelCollectionInput) (hR1 : inp.R = 1) :
    ∀ ℓ : ℕ, Nat.Prime ℓ → inp.monodromyDim ℓ = 11 := by
  have hsp4 : Module.finrank ℚ (sp4LieSubmodule ℚ) = 10 :=
    (sp4_finrank_proved ℚ (by norm_num)).1
  intro ℓ hℓ
  rw [inp.h_monodromy_from_goursat ℓ hℓ, hsp4]
  simp [hR1]

theorem prop_3_2_multi_siegel_monodromy_proved
    (inp : SiegelCollectionInput) :
    ∀ ℓ : ℕ, Nat.Prime ℓ → inp.monodromyDim ℓ = 1 + 10 * inp.R := by
  have hsp4 : Module.finrank ℚ (sp4LieSubmodule ℚ) = 10 :=
    (sp4_finrank_proved ℚ (by norm_num)).1
  intro ℓ hℓ
  rw [inp.h_monodromy_from_goursat ℓ hℓ, hsp4]
  simp [mul_comm]

theorem prop_3_3_gl4_to_sp4_lift_proved
    (K : Type*) [Field K]
    (h a aInv φ₁ : Matrix (Fin 4) (Fin 4) K)
    (ha_left : aInv * a = 1) (ha_right : a * aInv = 1)
    (ha_sq : a * a = -(symplecticJ K) * (h.transpose * symplecticJ K * h))
    (ha_sym : a.transpose * symplecticJ K = symplecticJ K * a)
    (ha_comm : a * φ₁ = φ₁ * a) :
    IsSp4 (h * aInv) ∧
    (h * aInv) * φ₁ * a = h * φ₁ := by
  have hJsq : symplecticJ K * symplecticJ K = -(1 : Matrix (Fin 4) (Fin 4) K) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [symplecticJ, Matrix.mul_apply, Fin.sum_univ_four]
  have hJaa : symplecticJ K * (a * a) = h.transpose * symplecticJ K * h := by
    rw [ha_sq, ← Matrix.mul_assoc, Matrix.mul_neg, hJsq, neg_neg, Matrix.one_mul]
  have haInvT : aInv.transpose * a.transpose = 1 := by
    rw [← Matrix.transpose_mul, ha_right, Matrix.transpose_one]
  constructor
  · unfold IsSp4
    calc
      (h * aInv).transpose * symplecticJ K * (h * aInv)
        = aInv.transpose * (h.transpose * symplecticJ K * h) * aInv := by
            rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
      _ = aInv.transpose * (symplecticJ K * (a * a)) * aInv := by rw [hJaa]
      _ = aInv.transpose * ((symplecticJ K * a) * a) * aInv := by simp [Matrix.mul_assoc]
      _ = aInv.transpose * ((a.transpose * symplecticJ K) * a) * aInv := by rw [← ha_sym]
      _ = (aInv.transpose * a.transpose) * symplecticJ K * (a * aInv) := by simp [Matrix.mul_assoc]
      _ = 1 * symplecticJ K * 1 := by rw [haInvT, ha_right]
      _ = symplecticJ K := by simp
  · calc
      (h * aInv) * φ₁ * a = h * aInv * (φ₁ * a) := by simp [Matrix.mul_assoc]
      _ = h * aInv * (a * φ₁) := by rw [← ha_comm]
      _ = h * (aInv * a) * φ₁ := by simp [Matrix.mul_assoc]
      _ = h * φ₁ := by rw [ha_left, Matrix.mul_one]

theorem thm_1_siegel_mt_gpc_proved
    (inp : SiegelCollectionInput) :
    (∀ ℓ : ℕ, Nat.Prime ℓ → inp.monodromyDim ℓ = 1 + 10 * inp.R) ∧
    inp.mtDim = 1 + 10 * inp.R ∧
    inp.noriDim = 1 + 10 * inp.R ∧
    inp.trdeg = 1 + 10 * inp.R ∧
    (inp.R = 1 → inp.trdeg = 11 ∧ inp.mtDim = 11) ∧
    (kurokawa20Weight.w = 37 ∧
     kurokawa20Weight.htIndices = ![0, 18, 19, 37] ∧
     (kurokawa20Weight.htIndices 1 - kurokawa20Weight.htIndices 0 ≠
      kurokawa20Weight.htIndices 2 - kurokawa20Weight.htIndices 1)) := by
  have hsp4 : Module.finrank ℚ (sp4LieSubmodule ℚ) = 10 :=
    (sp4_finrank_proved ℚ (by norm_num)).1
  have hmono : ∀ ℓ : ℕ, Nat.Prime ℓ → inp.monodromyDim ℓ = 1 + 10 * inp.R :=
    prop_3_2_multi_siegel_monodromy_proved inp
  have h2 : inp.monodromyDim 2 = 1 + 10 * inp.R := hmono 2 Nat.prime_two
  have hnori_le : inp.noriDim ≤ 1 + 10 * inp.R := by
    have h := inp.h_nori_le_exp
    rw [hsp4] at h
    simpa [mul_comm] using h
  have htrdeg : inp.trdeg = 1 + 10 * inp.R := by
    have hlo := inp.h_oaim_lower
    have hhi := inp.h_nori_upper
    omega
  have hnori : inp.noriDim = 1 + 10 * inp.R := by
    have hhi := inp.h_nori_upper
    omega
  have hmt : inp.mtDim = 1 + 10 * inp.R := by
    have huniv : inp.f0Sys.mtIdeals = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr inp.f0Sys.hodge_nontrivial_ideal
    have htorus : inp.f0Sys.mtTorusDim = 1 :=
      le_antisymm inp.f0Sys.hTorus_le inp.f0Sys.hodge_nontrivial_torus
    rw [inp.h_mt_eq_f0, huniv, htorus]
    simp [inp.h_ideal_dims, hsp4, mul_comm]
  refine ⟨hmono, hmt, hnori, htrdeg, ?_, ?_⟩
  · intro hR1; rw [hR1] at htrdeg hmt; exact ⟨htrdeg, hmt⟩
  · refine ⟨by decide, ?_, by decide⟩
    ext i; fin_cases i <;> decide

end SiegelHilbert118
end
end
