/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.MvPolynomial.Basic
public import SiegelHilbert118.Paper.Statements
public import SiegelHilbert118.Proofs.PeriodFields
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace SiegelHilbert118
open Matrix Finset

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



open PeriodFields
open scoped Cardinal

private theorem proportional_mem {C : Type*} [Field C] {k : Subfield C}
    (A : IntermediateField k C) {x y : C} (h : AlgProportional k x y) (hy : y ∈ A) :
    x ∈ A := by
  have hxy : x / y ∈ A := A.algebraMap_mem (⟨_, h.2.2⟩ : k)
  simpa only [div_mul_cancel₀ x h.2.1] using mul_mem hxy hy

private theorem shifted_independent {C ι : Type*} [Field C] {k : Subfield C}
    {t : C} {x y : ι → C} (hx : AlgebraicIndependent k (Option.elim' t x))
    (e : ι → ℤ) (h : ∀ i, AlgProportional k (y i) (t ^ e i * x i)) :
    AlgebraicIndependent k (Option.elim' t y) := by
  let lam : ι → k := fun i => ⟨_, (h i).2.2⟩
  have nz : ∀ i, lam i ≠ 0 := fun i he =>
    div_ne_zero (h i).1 (h i).2.1 (congrArg (fun z : k => (z : C)) he)
  have eq : y = fun i => algebraMap k C (lam i) * t ^ (e i) * x i := by
    funext i
    rw [mul_assoc]
    exact (div_mul_cancel₀ _ (h i).2.1).symm
  rw [eq]
  exact tateShift t x hx lam nz e

/-- A spanning family with as many members as the orbit lower bound is free. -/
private theorem generators {C ι : Type} [Field C] {k : Subfield C} [Fintype ι]
    (g : ι → C) (lb : #ι ≤ Algebra.trdeg k (IntermediateField.adjoin k (Set.range g))) :
    AlgebraicIndependent k g ∧ Algebra.trdeg k (IntermediateField.adjoin k (Set.range g)) = #ι := by
  let A := IntermediateField.adjoin k (Set.range g)
  let gA : ι → A := fun i => ⟨g i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have full : IntermediateField.adjoin k (Set.range gA) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : (y : C) ∈ IntermediateField.adjoin k (Set.range g) := y.2
    have hmap : (IntermediateField.adjoin k (Set.range gA)).map A.val =
        IntermediateField.adjoin k (Set.range g) := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    rw [← hmap] at hy
    obtain ⟨z, hz, hzy⟩ := hy
    rwa [← (show z = y from Subtype.ext hzy)]
  have alg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range gA)) A := by
    constructor
    intro y
    apply isAlgebraic_of_mem_adjoin_subalgebra (Set.range gA)
    rw [full]
    trivial
  have basis := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k gA lb
  exact ⟨basis.1.map' (f := A.val) A.val.injective, basis.cardinalMk_eq_trdeg.symm⟩


/-- Theorems 2 and 3, given the comparison and analytic formulas, volume bounds and
translation test. The last clause excludes roots in any proposed period fraction field
given independence of the Tate and quadric coordinates and algebraic descent there.
Only positive values carry the arbitrary even twist. Weight 20 gives the Kurokawa list. -/
theorem siegel_critical_periods
    {C : Type*} [Field C] {k : Subfield C}
    (inp : SiegelStdLInput C k)
    (W : WanBoundsModel C k inp.t (peterssonQuadric inp.P) (2 * inp.κ - 3)) :
    let w : ℕ := 2 * inp.κ - 3
    (AlgProportional k inp.cPlusW (inp.t ^ (-(w : ℤ)) * peterssonQuadric inp.P) ∧
    AlgProportional k inp.cMinusW (inp.t ^ (-(w : ℤ)) * peterssonQuadric inp.P) ∧
    (∀ m : ℕ, IsCriticalStdPos inp.κ (m : ℤ) →
      AlgProportional k (inp.L_std (m : ℤ)) (inp.t ^ (3 * (m : ℤ)) * inp.cPlusW) ∧
      AlgProportional k (inp.L_std (m : ℤ)) (inp.t ^ (3 * (m : ℤ) - (w : ℤ)) * peterssonQuadric inp.P) ∧
      AlgProportional k (inp.L_std_tw m) (inp.t ^ (3 * (m : ℤ) - (w : ℤ)) * peterssonQuadric inp.P) ∧
      AlgProportional k (inp.L_std (1 - (m : ℤ))) (inp.t ^ (2 * (1 - (m : ℤ))) * inp.cMinusW) ∧
      AlgProportional k (inp.L_std (1 - (m : ℤ)))
        (inp.t ^ (2 * (1 - (m : ℤ)) - (w : ℤ)) * peterssonQuadric inp.P))) ∧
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
      (W.isEffective (inp.L_std 18) ∧ W.wanDeg (inp.L_std 18) = (92 : WithTop ℕ))) ∧
    (∀ F : Subfield C, AlgebraicIndependent k (![inp.t, peterssonQuadric inp.P] : Fin 2 → C) →
      let A := IntermediateField.adjoin k ({inp.t, peterssonQuadric inp.P} : Set C)
      (∀ x ∈ F, IsAlgebraic A x → x ∈ A) →
      ∀ (z : C) (b : ℤ), AlgProportional k z (inp.t ^ b * peterssonQuadric inp.P) →
      ∀ h : ℕ, 2 ≤ h → ∀ x ∈ F, x ^ h ≠ z) := by
  intro w
  obtain ⟨parity, values, hi, hn, hp, hm, hq, h20⟩ := thm_3_std_L_effectiveness inp W
  refine ⟨thm_2_darboux_and_std_L inp, parity, values, hi, hn, hp, hm, hq, h20, ?_⟩
  intro F hind A descent z b hz h hh x hx heq
  let q := peterssonQuadric inp.P
  let lam : k := ⟨z / (inp.t ^ b * q), hz.2.2⟩
  have hlam : lam ≠ 0 := fun he =>
    div_ne_zero hz.1 hz.2.1 (congrArg (fun y : k => (y : C)) he)
  have hz' : z = algebraMap k C lam * inp.t ^ b * q := by
    rw [mul_assoc]
    exact (div_mul_cancel₀ z hz.2.1).symm
  have ht : inp.t ∈ A := IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
  have hqA : q ∈ A := IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ rfl)
  have hzA : z ∈ A := by
    rw [hz']
    exact mul_mem (mul_mem (A.algebraMap_mem lam) (zpow_mem ht _)) hqA
  let c : A := ⟨z, hzA⟩
  have hc : c ≠ 0 := fun he => hz.1 (congrArg (fun y : A => (y : C)) he)
  have halg : IsAlgebraic A x := PeriodFields.isAlgebraic_of_zpow_mem
    (D := (h : ℤ)) (by omega) hc (by rw [zpow_natCast]; exact heq)
  exact (PeriodFields.noRadical (C := C) h hh lam hlam b).2 inp.t q hind x
    (descent x hx halg) (heq.trans hz')

/-- Theorem 4(3) and Theorem 6.7. Given the signed comparison, endpoint nonvanishing
and volume estimates, derive the sharp threshold. Given also the Yoshida factorization
and the orbit lower bound for the entire Betti family, derive the signed field degree and independence for
every affine basis of periods and to every corresponding choice of nonzero values. -/
theorem hilbert_critical_periods
    {d : ℕ} {C : Type} [Field C] {k : Subfield C} (sh : SignedShimuraInput d C k) :
    (∀ (ε : Fin d → ZMod 2) (m : ℕ), 1 ≤ m → m ≤ sh.κ - 1 → sh.L_hilb ε m ≠ 0 →
      AlgProportional k (sh.L_hilb ε m)
        (sh.t ^ ((d : ℤ) * ((m : ℤ) - (sh.κ : ℤ) + 1)) * sh.alpha (sh.delta + ε)) ∧
      (m ≤ sh.κ - 2 → ¬ sh.isEffective (sh.L_hilb ε m))) ∧
    (∀ ε : Fin d → ZMod 2,
      sh.isEffective (sh.L_hilb ε (sh.κ - 1)) ∧
      sh.wanDeg (sh.L_hilb ε (sh.κ - 1)) = ((1 + d * (sh.κ - 1) : ℕ) : WithTop ℕ)) ∧
    (∀ cPlus cMinus : Fin d → C, (∀ i, cPlus i ≠ 0) → (∀ i, cMinus i ≠ 0) →
      (∀ ε, AlgProportional k (sh.shimuraU ε)
        (∏ i : Fin d, if ε i = 1 then cPlus i else cMinus i)) →
      ((d + 2 : ℕ) : Cardinal) ≤ Algebra.trdeg k
        (IntermediateField.adjoin k (Set.range (Option.elim' sh.t sh.alpha))) →
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range (Option.elim' sh.t sh.shimuraU))) =
        ↑(d + 2 : ℕ) ∧
      ∀ ε : Fin (d + 1) → (Fin d → ZMod 2), IsF2AffineBasis ε →
        AlgebraicIndependent k (Option.elim' sh.t (fun j => sh.shimuraU (ε j))) ∧
        ∀ m : Fin (d + 1) → ℕ, (∀ j, 1 ≤ m j ∧ m j ≤ sh.κ - 1 ∧ sh.L_hilb (ε j) (m j) ≠ 0) →
          AlgebraicIndependent k (Option.elim' sh.t (fun j => sh.L_hilb (ε j) (m j)))) := by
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
  refine ⟨?_, ?_, ?_⟩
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
    refine ⟨?_, hdeg⟩
    rw [sh.eff_iff_lt_top, hdeg]
    exact WithTop.coe_lt_top _
  · intro cp cm hp hm yoshida orbit
    let g : Option (Option (Fin d)) → C :=
      Option.elim' sh.t (Option.elim' (∏ i, cm i) (fun i => cp i / cm i))
    let A := IntermediateField.adjoin k (Set.range g)
    let U := IntermediateField.adjoin k (Set.range (Option.elim' sh.t sh.shimuraU))
    let T := IntermediateField.adjoin k (Set.range (Option.elim' sh.t sh.alpha))
    obtain ⟨mem, transfer⟩ := affineProducts (K := k) sh.t cp cm sh.ht_ne hp hm
    have ua : U ≤ A := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨i, rfl⟩
      cases i with
      | none => exact IntermediateField.subset_adjoin k _ ⟨none, rfl⟩
      | some ε => exact proportional_mem A (yoshida ε) (mem ε)
    have tu : T ≤ U := by
      have ht : sh.t ∈ U := IntermediateField.subset_adjoin k _ ⟨none, rfl⟩
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨i, rfl⟩
      cases i with
      | none => exact ht
      | some η =>
        obtain ⟨ε, rfl⟩ : ∃ ε, sh.delta + ε = η := ⟨η - sh.delta, add_sub_cancel _ _⟩
        exact proportional_mem U (sh.h_bsw_bridge ε)
          (mul_mem (pow_mem ht _) (IntermediateField.subset_adjoin k _ ⟨some ε, rfl⟩))
    have lower : ((d + 2 : ℕ) : Cardinal) ≤ Algebra.trdeg k U :=
      orbit.trans (trdeg_le_of_injective (IntermediateField.inclusion tu)
        (IntermediateField.inclusion tu).injective)
    have upper : Algebra.trdeg k U ≤ Algebra.trdeg k A :=
      trdeg_le_of_injective (IntermediateField.inclusion ua) (IntermediateField.inclusion ua).injective
    have card : #(Option (Option (Fin d))) = ((d + 2 : ℕ) : Cardinal) := by
      simp only [Cardinal.mk_fintype, Fintype.card_option, Fintype.card_fin]
    obtain ⟨ind, deg⟩ := generators (k := k) g (card.trans_le (lower.trans upper))
    refine ⟨le_antisymm (upper.trans (deg.trans card).le) lower, ?_⟩
    intro ε hε
    have products := ((transfer ε hε).2 ind).1
    have periods : AlgebraicIndependent k (Option.elim' sh.t (fun j => sh.shimuraU (ε j))) := by
      apply shifted_independent products (fun _ => 0)
      intro j
      simpa only [zpow_zero, one_mul, yoshidaProduct] using yoshida (ε j)
    refine ⟨periods, ?_⟩
    intro m hm'
    apply shifted_independent periods (fun j => ((d * m j : ℕ) : ℤ))
    intro j
    simpa only [zpow_natCast] using
      sh.h_shimura_L (ε j) (m j) (hm' j).1 (hm' j).2.1 (hm' j).2.2

end SiegelHilbert118
end
end
