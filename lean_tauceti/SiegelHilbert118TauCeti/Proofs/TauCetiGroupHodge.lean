/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import SiegelHilbert118TauCeti.Defs.Basic
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Connected
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.LinearlyReductive
public import TauCeti.Algebra.AlgebraicGroup.SpecialOrthogonal.Connected
public import TauCeti.Algebra.AlgebraicGroup.SpecialOrthogonal.Semisimple
public import TauCeti.Algebra.AlgebraicGroup.SpecialOrthogonal.Reductive
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.CentralIsogeny
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Connected
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Semisimple
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.SmoothConnected
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Semisimple
public import TauCeti.Algebra.AlgebraicGroup.Reductive.NormalSubgroup
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Isogeny
import TauCeti.Algebra.AlgebraicGroup.Semisimple.Reductive
public import TauCeti.Geometry.Hodge.Structure
public import TauCeti.Geometry.Hodge.Tate.Basic
public import TauCeti.Geometry.Hodge.Tate.Twist
public import TauCeti.Geometry.Hodge.Mixed.Basic
public import TauCeti.Geometry.Hodge.Mixed.Decomposition
public import TauCeti.Geometry.Hodge.Mixed.Strictness

/-! # Phase-2 Lane A Proofs (Part 1): Algebraic Group Schemes & Hodge Structures (`P2.1`--`P2.3`)

Proves:
- `tauceti_sp4_group_scheme_properties_proved` (`P2.1`)
- `tauceti_so4_sl2_pgl2_group_schemes_proved` (`P2.2`)
- `tauceti_hodge_f0_conjugation_and_strictness_proved` (`P2.3`) -/

@[expose] public section
noncomputable section

namespace SiegelHilbert118TauCeti

open CategoryTheory

universe u

/-! ### Theorem P2.1: Siegel $\mathrm{Sp}_4$ Algebraic Group Schemes -/

private lemma sp4PowerHopf_reductive (k : Type u) [Field k] :
    ∀ R : ℕ, TauCeti.reductiveCommHopfAlgProperty k (sp4PowerHopf k R)
  | 0 => TauCeti.GeneralLinear.reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra k 1
  | n + 1 =>
      TauCeti.reductiveCommHopfAlgProperty.tensorProduct _ _
        (TauCeti.Symplectic.reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra k 2)
        (sp4PowerHopf_reductive k n)

theorem tauceti_sp4_group_scheme_properties_proved (k : Type u) [Field k] [CharZero k] (R : ℕ) :
    TauCeti.geometricallyConnectedCommHopfAlgProperty k
      (TauCeti.Symplectic.coordinateHopfAlgebra k 2) ∧
    TauCeti.reductiveCommHopfAlgProperty k
      (TauCeti.Symplectic.finiteTypeCoordinateHopfAlgebra k 2) ∧
    TauCeti.linearlyReductiveCommHopfAlgProperty k
      (TauCeti.Symplectic.coordinateHopfAlgebra k 2) ∧
    TauCeti.reductiveCommHopfAlgProperty k (sp4PowerHopf k R) ∧
    (∀ (I : TauCeti.HopfIdeal k (sp4PowerHopf k R)), I.IsNormal →
      Algebra.Smooth k (TauCeti.FiniteTypeCommHopfAlgCat.quotient (sp4PowerHopf k R) I) →
      TauCeti.geometricallyConnectedCommHopfAlgProperty k
        (TauCeti.FiniteTypeCommHopfAlgCat.quotient (sp4PowerHopf k R) I).obj →
      TauCeti.reductiveCommHopfAlgProperty k
        (TauCeti.FiniteTypeCommHopfAlgCat.quotient (sp4PowerHopf k R) I)) := by
  have hR := sp4PowerHopf_reductive k R
  refine ⟨TauCeti.Symplectic.geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k 2,
          TauCeti.Symplectic.reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra k 2,
          TauCeti.Symplectic.linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra k 2,
          hR, ?_⟩
  intro I hI hsm hconn
  exact TauCeti.reductiveCommHopfAlgProperty.quotient_of_isNormal hR I hI hsm hconn

/-! ### Theorem P2.2: Hilbert/Asai $\mathrm{SO}_4$, $\mathrm{SL}_2$, and $\mathrm{PGL}_2$ Group Schemes -/

private lemma sl2PowerHopf_reductive (k : Type u) [Field k] :
    ∀ R : ℕ, TauCeti.reductiveCommHopfAlgProperty k (sl2PowerHopf k R)
  | 0 => TauCeti.GeneralLinear.reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra k 1
  | n + 1 =>
      TauCeti.reductiveCommHopfAlgProperty.tensorProduct _ _
        ((TauCeti.SpecialLinear.semisimpleCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra k 2).reductive)
        (sl2PowerHopf_reductive k n)

private lemma so4PowerHopf_reductive (k : Type u) [Field k] [NeZero (2 : k)] :
    ∀ R : ℕ, TauCeti.reductiveCommHopfAlgProperty k (so4PowerHopf k R)
  | 0 => TauCeti.GeneralLinear.reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra k 1
  | n + 1 =>
      TauCeti.reductiveCommHopfAlgProperty.tensorProduct _ _
        (TauCeti.SpecialOrthogonal.reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra k 4)
        (so4PowerHopf_reductive k n)

theorem tauceti_so4_sl2_pgl2_group_schemes_proved (k : Type u) [Field k] [NeZero (2 : k)] (R : ℕ) :
    TauCeti.geometricallyConnectedCommHopfAlgProperty k
      (TauCeti.SpecialOrthogonal.coordinateHopfAlgebra k 4) ∧
    TauCeti.semisimpleCommHopfAlgProperty k
      (TauCeti.SpecialOrthogonal.finiteTypeCoordinateHopfAlgebra k 4) ∧
    TauCeti.reductiveCommHopfAlgProperty k
      (TauCeti.SpecialOrthogonal.finiteTypeCoordinateHopfAlgebra k 4) ∧
    TauCeti.geometricallyConnectedCommHopfAlgProperty k
      (TauCeti.SpecialLinear.coordinateHopfAlgebra k 2) ∧
    TauCeti.semisimpleCommHopfAlgProperty k
      (TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra k 2) ∧
    TauCeti.CommHopfAlgCat.IsCentralIsogeny (TauCeti.SpecialLinear.conjugationMap (n := 2) k) ∧
    TauCeti.geometricallyConnectedCommHopfAlgProperty k
      (TauCeti.ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) ∧
    TauCeti.semisimpleCommHopfAlgProperty k
      (TauCeti.FiniteTypeCommHopfAlgCat.of k
        (TauCeti.ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)) ∧
    TauCeti.reductiveCommHopfAlgProperty k (sl2PowerHopf k R) ∧
    TauCeti.reductiveCommHopfAlgProperty k (so4PowerHopf k R) :=
  ⟨TauCeti.SpecialOrthogonal.geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k 4,
   TauCeti.SpecialOrthogonal.semisimpleCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra k 4 (by decide),
   TauCeti.SpecialOrthogonal.reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra k 4,
   TauCeti.SpecialLinear.geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k 2,
   TauCeti.SpecialLinear.semisimpleCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra k 2,
   TauCeti.SpecialLinear.isCentralIsogeny_conjugationMap (n := 2) k,
   TauCeti.ProjectiveGeneralLinear.geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra 2 k,
   TauCeti.ProjectiveGeneralLinear.semisimpleCommHopfAlgProperty_coordinateHopfAlgebra 2 k,
   sl2PowerHopf_reductive k R,
   so4PowerHopf_reductive k R⟩

/-! ### Theorem P2.3: Pure Weight-$0$ Hodge Conjugation & Deligne's Mixed Hodge Strictness Lift -/

theorem tauceti_hodge_f0_conjugation_and_strictness_proved
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ω : TauCeti.Hodge.Conjugation W} (hs : TauCeti.Hodge.HodgeStructureOn W ω 0) :
    (∀ x : W, ω.toEquiv x = x → (x ∈ hs.F 0 ↔ x ∈ hs.piece 0)) ∧
    (∀ U : Submodule ℂ W, (∀ x ∈ U, ω.toEquiv x ∈ U) → U ≤ hs.F 0 → U ≤ hs.piece 0) ∧
    (∀ (m p : ℤ), (hs.tateTwist m).F p = hs.F (p + m)) ∧
    (∀ {Vℤ Vℚ Vℂ V'ℤ V'ℚ V'ℂ : Type}
      [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
      [AddCommGroup V'ℤ] [AddCommGroup V'ℚ] [Module ℚ V'ℚ] [AddCommGroup V'ℂ] [Module ℂ V'ℂ]
      {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ} {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
      {ι'ℚ : V'ℤ →ₗ[ℤ] V'ℚ} {ι'ℂ : V'ℤ →ₗ[ℤ] V'ℂ} {h'ℚ : IsBaseChange ℚ ι'ℚ} {h'ℂ : IsBaseChange ℂ ι'ℂ}
      (M₁ : TauCeti.Hodge.MixedHodgeStructure hℚ hℂ)
      (M₂ : TauCeti.Hodge.MixedHodgeStructure h'ℚ h'ℂ)
      (f : TauCeti.Hodge.MixedHodgeStructure.Hom M₁ M₂) (p : ℤ),
      LinearMap.range f.toLinearMap ⊓ M₂.F p = (M₁.F p).map f.toLinearMap) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hs.mem_piece_iff, zero_sub]
    constructor
    · intro hxF
      refine ⟨hxF, ?_⟩
      rw [hs.mem_conjF_iff, hx]
      exact hxF
    · exact fun h => h.1
  · intro U hUω hUF x hxU
    rw [hs.mem_piece_iff, zero_sub]
    refine ⟨hUF hxU, ?_⟩
    rw [hs.mem_conjF_iff]
    exact hUF (hUω x hxU)
  · intro m p
    exact hs.tateTwist_F m p
  · exact fun M₁ M₂ f p => f.range_inf_F_eq_map_F p

end SiegelHilbert118TauCeti
end
end
