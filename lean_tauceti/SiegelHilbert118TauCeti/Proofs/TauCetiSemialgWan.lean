/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import SiegelHilbert118TauCeti.Defs.Basic
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialOrthogonal.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.Reconstruction
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.RepresentationTheory.Irreducible

/-! # Lane B Proofs (Part 1): Real Semialgebraic Volumes, Matrix Coefficients, and Tannakian Reconstruction

Proves the three declarations assigned to `TauCetiSemialgWan.lean`:
- `tauceti_semialgebraic_wan_volumes_proved` (P2.9: real-coefficient `TauCeti.IsSemialgebraic`
  and Lebesgue measure properties — auxiliary volume statement over `ℝ`);
- `tauceti_matrix_coeff_right_translation_proved` (P2.10: `G`-equivariance and injectivity of
  the matrix-coefficient right-translation map for irreducible representations);
- `tauceti_tannaka_reconstruction_point_proved` (P2.15: multiplicative global functional and
  group-point reconstruction for `Sp_4` and `SO_4` via `TauCeti.Tannaka.Reconstruction`). -/

@[expose] public section
noncomputable section

namespace SiegelHilbert118TauCeti

open Matrix Finset CategoryTheory MeasureTheory

universe u

/-! ### P2.9: Real-Coefficient Semialgebraic Volume Properties -/

private lemma hasRealSemialgebraicVolume_one (x : ℝ) : HasRealSemialgebraicVolume 1 x := by
  let S : Set (Fin 1 → ℝ) :=
    {v | 0 ≤ MvPolynomial.eval v (MvPolynomial.X 0)} ∩
      {v | MvPolynomial.eval v (MvPolynomial.X 0) ≤ MvPolynomial.eval v (MvPolynomial.C |x|)}
  refine ⟨S, ?_, ?_⟩
  · exact (TauCeti.isSemialgebraic_eval_nonneg (MvPolynomial.X (0 : Fin 1))).inter
      (TauCeti.isSemialgebraic_eval_le (MvPolynomial.X (0 : Fin 1)) (MvPolynomial.C |x|))
  · have hS : S = Set.univ.pi (fun _ : Fin 1 => Set.Icc (0 : ℝ) |x|) := by
      ext v
      simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, MvPolynomial.eval_X, MvPolynomial.eval_C,
        Set.mem_univ_pi, Set.mem_Icc]
      constructor
      · intro h i
        fin_cases i
        exact h
      · intro h
        exact h 0
    rw [hS, MeasureTheory.volume_pi_pi, Fin.prod_univ_one, Real.volume_Icc, sub_zero]

private lemma hasRealSemialgebraicVolume_mul {m₁ m₂ : ℕ} {x₁ x₂ : ℝ}
    (h₁ : HasRealSemialgebraicVolume m₁ x₁) (h₂ : HasRealSemialgebraicVolume m₂ x₂) :
    HasRealSemialgebraicVolume (m₁ + m₂) (x₁ * x₂) := by
  rcases h₁ with ⟨S₁, hS₁, hv₁⟩
  rcases h₂ with ⟨S₂, hS₂, hv₂⟩
  refine ⟨Fin.appendEquiv m₁ m₂ '' (S₁ ×ˢ S₂), hS₁.image_appendEquiv_prod hS₂, ?_⟩
  let e : (Fin m₁ → ℝ) × (Fin m₂ → ℝ) ≃ᵐ (Fin (m₁ + m₂) → ℝ) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m₁ ⊕ Fin m₂ => ℝ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (m₁ + m₂) => ℝ) finSumFinEquiv)
  have he : MeasurePreserving e volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin (m₁ + m₂) => ℝ) finSumFinEquiv).comp
      (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m₁ ⊕ Fin m₂ => ℝ))
  have hfun : (e : (Fin m₁ → ℝ) × (Fin m₂ → ℝ) → (Fin (m₁ + m₂) → ℝ)) = Fin.appendEquiv m₁ m₂ := by
    funext p k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · change (MeasurableEquiv.piCongrLeft (fun _ : Fin (m₁ + m₂) => ℝ) finSumFinEquiv
        ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m₁ ⊕ Fin m₂ => ℝ)).symm p))
        (finSumFinEquiv (Sum.inl i)) = Fin.append p.1 p.2 (Fin.castAdd m₂ i)
      rw [MeasurableEquiv.piCongrLeft_apply_apply, Fin.append_left]
      rfl
    · change (MeasurableEquiv.piCongrLeft (fun _ : Fin (m₁ + m₂) => ℝ) finSumFinEquiv
        ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m₁ ⊕ Fin m₂ => ℝ)).symm p))
        (finSumFinEquiv (Sum.inr j)) = Fin.append p.1 p.2 (Fin.natAdd m₁ j)
      rw [MeasurableEquiv.piCongrLeft_apply_apply, Fin.append_right]
      rfl
  have himg : (Fin.appendEquiv m₁ m₂ '' (S₁ ×ˢ S₂)) = e.symm ⁻¹' (S₁ ×ˢ S₂) := by
    rw [← hfun, e.image_eq_preimage_symm]
  rw [himg, (he.symm e).measure_preimage_emb e.symm.measurableEmbedding]
  change (volume.prod volume) (S₁ ×ˢ S₂) = ENNReal.ofReal |x₁ * x₂|
  rw [Measure.prod_prod, hv₁, hv₂, ← ENNReal.ofReal_mul (abs_nonneg x₁), ← abs_mul]

/-- Proof of Theorem P2.9 (real-coefficient semialgebraic volume properties over `ℝ`). -/
theorem tauceti_semialgebraic_wan_volumes_proved :
    (∀ x : ℝ, HasRealSemialgebraicVolume 1 x) ∧
    (∀ (m : ℕ) (x : ℝ), HasRealSemialgebraicVolume m x → HasRealSemialgebraicVolume (m + 1) x) ∧
    (∀ (m₁ m₂ : ℕ) (x₁ x₂ : ℝ),
      HasRealSemialgebraicVolume m₁ x₁ → HasRealSemialgebraicVolume m₂ x₂ →
      HasRealSemialgebraicVolume (m₁ + m₂) (x₁ * x₂)) ∧
    (∀ (m : ℕ) (S₁ S₂ : Set (Fin m → ℝ)),
      TauCeti.IsSemialgebraic S₁ → TauCeti.IsSemialgebraic S₂ →
      MeasurableSet S₁ → MeasurableSet S₂ → Disjoint S₁ S₂ →
      TauCeti.IsSemialgebraic (S₁ ∪ S₂) ∧
      MeasureTheory.volume (S₁ ∪ S₂) = MeasureTheory.volume S₁ + MeasureTheory.volume S₂) := by
  refine ⟨hasRealSemialgebraicVolume_one, ?_, fun _ _ _ _ h₁ h₂ => hasRealSemialgebraicVolume_mul h₁ h₂, ?_⟩
  · intro m x h
    simpa [mul_one] using hasRealSemialgebraicVolume_mul h (hasRealSemialgebraicVolume_one 1)
  · intro m S₁ S₂ hS₁ hS₂ _ hM₂ hdisj
    exact ⟨hS₁.union hS₂, measure_union hdisj hM₂⟩

/-! ### P2.10: Matrix-Coefficient Right-Translation Representation -/

/-- Proof of Theorem P2.10 (matrix-coefficient right-translation `G`-equivariance and injectivity
for irreducible representations with a nonzero matrix coefficient). -/
theorem tauceti_matrix_coeff_right_translation_proved
    {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) (lam : Module.Dual K V) :
    let T : V →ₗ[K] (G → K) :=
      { toFun := fun w g => lam (ρ g w)
        map_add' := fun w₁ w₂ => by ext g; simp
        map_smul' := fun c w => by ext g; simp }
    (∀ (h : G) (w : V), T (ρ h w) = rightRegularRep K G h (T w)) ∧
    (∀ (v : V), T v = matrixCoeff ρ lam v) ∧
    (∀ (v : V), ρ.IsIrreducible → matrixCoeff ρ lam v ≠ 0 → Function.Injective T) := by
  intro T
  have heq : ∀ (h : G) (w : V), T (ρ h w) = rightRegularRep K G h (T w) := by
    intro h w
    ext g
    simp [T, rightRegularRep, map_mul]
  refine ⟨heq, fun _ => rfl, ?_⟩
  intro v hirr hv
  have : ρ.IsIrreducible := hirr
  let f : Representation.IntertwiningMap ρ (rightRegularRep K G) :=
    { toLinearMap := T
      isIntertwining' := fun h => by
        ext w g
        exact congrFun (heq h w) g }
  rcases Representation.IsIrreducible.injective_or_eq_zero f with hinj | hzero
  · exact hinj
  · exfalso
    apply hv
    have hfv : f v = 0 := by rw [hzero]; rfl
    exact hfv

/-! ### P2.15: Tannakian Group-Point Reconstruction for `Sp_4` and `SO_4` -/

/-- Proof of Theorem P2.15 (Tannakian global functional multiplicativity and group-point recovery
for the coordinate Hopf algebras of `Sp_4` and `SO_4`). -/
theorem tauceti_tannaka_reconstruction_point_proved
    (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A] :
    (let H := TauCeti.Symplectic.coordinateHopfAlgebra k 2
     (∀ (η : Aut (TauCeti.FGComoduleCat.scalarExtensionMonoidalFunctor k H A)) (x y : H),
       TauCeti.Tannaka.globalFunctional k H A η (x * y) =
         TauCeti.Tannaka.globalFunctional k H A η x *
         TauCeti.Tannaka.globalFunctional k H A η y) ∧
     (∀ g : WithConv (H →ₐ[k] A),
       TauCeti.Tannaka.reconstructedPoint k H A
         (TauCeti.Tannaka.fgPointTensorIso k H A g) = g)) ∧
    (let H := TauCeti.SpecialOrthogonal.coordinateHopfAlgebra k 4
     (∀ (η : Aut (TauCeti.FGComoduleCat.scalarExtensionMonoidalFunctor k H A)) (x y : H),
       TauCeti.Tannaka.globalFunctional k H A η (x * y) =
         TauCeti.Tannaka.globalFunctional k H A η x *
         TauCeti.Tannaka.globalFunctional k H A η y) ∧
     (∀ g : WithConv (H →ₐ[k] A),
       TauCeti.Tannaka.reconstructedPoint k H A
         (TauCeti.Tannaka.fgPointTensorIso k H A g) = g)) := by
  exact
    ⟨⟨fun η x y => TauCeti.Tannaka.globalFunctional_mul k _ A η x y,
      fun g => TauCeti.Tannaka.reconstructedPoint_fgPointTensorIso k _ A g⟩,
     ⟨fun η x y => TauCeti.Tannaka.globalFunctional_mul k _ A η x y,
      fun g => TauCeti.Tannaka.reconstructedPoint_fgPointTensorIso k _ A g⟩⟩

end SiegelHilbert118TauCeti
end
end
