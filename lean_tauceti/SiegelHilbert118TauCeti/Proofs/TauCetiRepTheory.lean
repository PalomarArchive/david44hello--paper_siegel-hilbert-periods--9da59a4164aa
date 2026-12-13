/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import SiegelHilbert118TauCeti.Defs.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.Tactic

/-! # Phase-2 Lane A Proofs (Part 2): Representation Theory (`P2.4`--`P2.8`)

Proves:
- `tauceti_sp4_unique_symplectic_form_proved` (`P2.4`)
- `tauceti_sl2_prod_unique_orthogonal_form_proved` (`P2.5`)
- `tauceti_primitive_exterior_square_W_proved` (`P2.6`)
- `tauceti_projective_twist_descent_proved` (`P2.7`)
- `tauceti_clifford_index2_self_twist_proved` (`P2.8`) -/

@[expose] public section
noncomputable section

namespace SiegelHilbert118TauCeti

open Matrix Finset

/-! ### Theorem P2.4: Uniqueness of the Symplectic Invariant Form on $\mathrm{Sp}_4$ -/

private def sp4DiagNeg (K : Type*) [Field K] : Matrix.symplecticGroup (Fin 2) K :=
  ⟨Matrix.fromBlocks !![(-1 : K), 0; 0, 1] 0 0 !![(-1 : K), 0; 0, 1], by
    rw [SymplecticGroup.mem_iff]
    ext i j; rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]⟩

private def sp4Swap (K : Type*) [Field K] : Matrix.symplecticGroup (Fin 2) K :=
  ⟨Matrix.fromBlocks !![(0 : K), 1; 1, 0] 0 0 !![(0 : K), 1; 1, 0], by
    rw [SymplecticGroup.mem_iff]
    ext i j; rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]⟩

private def sp4UpperE00 (K : Type*) [Field K] : Matrix.symplecticGroup (Fin 2) K :=
  ⟨Matrix.fromBlocks 1 !![(1 : K), 0; 0, 0] 0 1, by
    rw [SymplecticGroup.mem_iff]
    ext i j; rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]⟩

private def sp4LowerE00 (K : Type*) [Field K] : Matrix.symplecticGroup (Fin 2) K :=
  ⟨Matrix.fromBlocks 1 0 !![(1 : K), 0; 0, 0] 1, by
    rw [SymplecticGroup.mem_iff]
    ext i j; rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]⟩

private lemma sp4_invariantForm_eq_smul (K : Type*) [Field K] (hchar : (2 : K) ≠ 0)
    (B : LinearMap.BilinForm K ((Fin 2 ⊕ Fin 2) → K))
    (hB : B ∈ TauCeti.Representation.invariantForms (TauCeti.stdSymplecticRep K 2)) :
    ∃ c : K, B = c • TauCeti.stdSymplecticBilinForm K 2 := by
  let e : (Fin 2 ⊕ Fin 2) → ((Fin 2 ⊕ Fin 2) → K) := fun i => Pi.single i (1 : K)
  have hinv : ∀ (g : Matrix.symplecticGroup (Fin 2) K) (i j : Fin 2 ⊕ Fin 2),
      B (g.1 *ᵥ e i) (g.1 *ᵥ e j) = B (e i) (e j) := by
    intro g i j
    have h1 := TauCeti.Representation.IsInvariantForm.apply
      (TauCeti.Representation.mem_invariantForms.mp hB) g (e i) (e j)
    simpa [TauCeti.stdSymplecticRep_apply_apply] using h1
  have hkill : ∀ x : K, (-x) = x → x = 0 := by
    intro x hx
    have h2 : (2 : K) * x = 0 := by linear_combination -hx
    exact (mul_eq_zero.mp h2).resolve_left hchar
  have hD0 : (sp4DiagNeg K).1 *ᵥ e (Sum.inl 0) = -(e (Sum.inl 0)) := by
    ext k; rcases k with a | a <;> fin_cases a <;>
      simp [sp4DiagNeg, e, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hD1 : (sp4DiagNeg K).1 *ᵥ e (Sum.inl 1) = e (Sum.inl 1) := by
    ext k; rcases k with a | a <;> fin_cases a <;>
      simp [sp4DiagNeg, e, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hD2 : (sp4DiagNeg K).1 *ᵥ e (Sum.inr 0) = -(e (Sum.inr 0)) := by
    ext k; rcases k with a | a <;> fin_cases a <;>
      simp [sp4DiagNeg, e, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hD3 : (sp4DiagNeg K).1 *ᵥ e (Sum.inr 1) = e (Sum.inr 1) := by
    ext k; rcases k with a | a <;> fin_cases a <;>
      simp [sp4DiagNeg, e, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
  have h01 : B (e (Sum.inl 0)) (e (Sum.inl 1)) = 0 :=
    hkill _ (by have := hinv (sp4DiagNeg K) (Sum.inl 0) (Sum.inl 1); rwa [hD0, hD1, map_neg, LinearMap.neg_apply] at this)
  have h10 : B (e (Sum.inl 1)) (e (Sum.inl 0)) = 0 :=
    hkill _ (by have := hinv (sp4DiagNeg K) (Sum.inl 1) (Sum.inl 0); rwa [hD1, hD0, map_neg] at this)
  have h03 : B (e (Sum.inl 0)) (e (Sum.inr 1)) = 0 :=
    hkill _ (by have := hinv (sp4DiagNeg K) (Sum.inl 0) (Sum.inr 1); rwa [hD0, hD3, map_neg, LinearMap.neg_apply] at this)
  have h30 : B (e (Sum.inr 1)) (e (Sum.inl 0)) = 0 :=
    hkill _ (by have := hinv (sp4DiagNeg K) (Sum.inr 1) (Sum.inl 0); rwa [hD3, hD0, map_neg] at this)
  have h12 : B (e (Sum.inl 1)) (e (Sum.inr 0)) = 0 :=
    hkill _ (by have := hinv (sp4DiagNeg K) (Sum.inl 1) (Sum.inr 0); rwa [hD1, hD2, map_neg] at this)
  have h21 : B (e (Sum.inr 0)) (e (Sum.inl 1)) = 0 :=
    hkill _ (by have := hinv (sp4DiagNeg K) (Sum.inr 0) (Sum.inl 1); rwa [hD2, hD1, map_neg, LinearMap.neg_apply] at this)
  have h23 : B (e (Sum.inr 0)) (e (Sum.inr 1)) = 0 :=
    hkill _ (by have := hinv (sp4DiagNeg K) (Sum.inr 0) (Sum.inr 1); rwa [hD2, hD3, map_neg, LinearMap.neg_apply] at this)
  have h32 : B (e (Sum.inr 1)) (e (Sum.inr 0)) = 0 :=
    hkill _ (by have := hinv (sp4DiagNeg K) (Sum.inr 1) (Sum.inr 0); rwa [hD3, hD2, map_neg] at this)
  have hS0 : (sp4Swap K).1 *ᵥ e (Sum.inl 0) = e (Sum.inl 1) := by
    ext k; rcases k with a | a <;> fin_cases a <;>
      simp [sp4Swap, e, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hS2 : (sp4Swap K).1 *ᵥ e (Sum.inr 0) = e (Sum.inr 1) := by
    ext k; rcases k with a | a <;> fin_cases a <;>
      simp [sp4Swap, e, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
  have h11 : B (e (Sum.inl 1)) (e (Sum.inl 1)) = B (e (Sum.inl 0)) (e (Sum.inl 0)) := by
    have := hinv (sp4Swap K) (Sum.inl 0) (Sum.inl 0); rwa [hS0] at this
  have h33 : B (e (Sum.inr 1)) (e (Sum.inr 1)) = B (e (Sum.inr 0)) (e (Sum.inr 0)) := by
    have := hinv (sp4Swap K) (Sum.inr 0) (Sum.inr 0); rwa [hS2] at this
  have h13 : B (e (Sum.inl 1)) (e (Sum.inr 1)) = B (e (Sum.inl 0)) (e (Sum.inr 0)) := by
    have := hinv (sp4Swap K) (Sum.inl 0) (Sum.inr 0); rwa [hS0, hS2] at this
  have h31 : B (e (Sum.inr 1)) (e (Sum.inl 1)) = B (e (Sum.inr 0)) (e (Sum.inl 0)) := by
    have := hinv (sp4Swap K) (Sum.inr 0) (Sum.inl 0); rwa [hS2, hS0] at this
  have hU0 : (sp4UpperE00 K).1 *ᵥ e (Sum.inl 0) = e (Sum.inl 0) := by
    ext k; rcases k with a | a <;> fin_cases a <;>
      simp [sp4UpperE00, e, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hU2 : (sp4UpperE00 K).1 *ᵥ e (Sum.inr 0) = e (Sum.inl 0) + e (Sum.inr 0) := by
    ext k; rcases k with a | a <;> fin_cases a <;>
      simp [sp4UpperE00, e, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
  have h00 : B (e (Sum.inl 0)) (e (Sum.inl 0)) = 0 := by
    have := hinv (sp4UpperE00 K) (Sum.inl 0) (Sum.inr 0)
    rw [hU0, hU2, map_add] at this
    linear_combination this
  have h20 : B (e (Sum.inr 0)) (e (Sum.inl 0)) = -(B (e (Sum.inl 0)) (e (Sum.inr 0))) := by
    have := hinv (sp4UpperE00 K) (Sum.inr 0) (Sum.inr 0)
    rw [hU2] at this
    simp only [map_add, LinearMap.add_apply, h00] at this
    linear_combination this
  have hL0 : (sp4LowerE00 K).1 *ᵥ e (Sum.inl 0) = e (Sum.inl 0) + e (Sum.inr 0) := by
    ext k; rcases k with a | a <;> fin_cases a <;>
      simp [sp4LowerE00, e, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hL2 : (sp4LowerE00 K).1 *ᵥ e (Sum.inr 0) = e (Sum.inr 0) := by
    ext k; rcases k with a | a <;> fin_cases a <;>
      simp [sp4LowerE00, e, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
  have h22 : B (e (Sum.inr 0)) (e (Sum.inr 0)) = 0 := by
    have := hinv (sp4LowerE00 K) (Sum.inl 0) (Sum.inr 0)
    rw [hL0, hL2, map_add, LinearMap.add_apply] at this
    linear_combination this
  refine ⟨-(B (e (Sum.inl 0)) (e (Sum.inr 0))), ?_⟩
  have hstd : ∀ i j : Fin 2 ⊕ Fin 2,
      TauCeti.stdSymplecticBilinForm K 2 (e i) (e j) = Matrix.J (Fin 2) K i j := by
    intro i j
    rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [TauCeti.stdSymplecticBilinForm_apply, e, Matrix.J]
  have hmat : ∀ i j : Fin 2 ⊕ Fin 2,
      B (e i) (e j) =
        -(B (e (Sum.inl 0)) (e (Sum.inr 0))) * TauCeti.stdSymplecticBilinForm K 2 (e i) (e j) := by
    intro i j
    rw [hstd]
    rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.J, h00, h01, h10, h11, h03, h30, h12, h21,
        h23, h32, h22, h33, h13, h20, h31]
  apply LinearMap.ext; intro v; apply LinearMap.ext; intro w
  have hv : v = ∑ i : Fin 2 ⊕ Fin 2, v i • e i := by
    ext k; simp [e, Pi.single_apply]
  have hw : w = ∑ j : Fin 2 ⊕ Fin 2, w j • e j := by
    ext k; simp [e, Pi.single_apply]
  rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, hv, hw]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hmat j i]; ring

private lemma finrank_eq_one_of_span_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (S : Submodule K V) (v : V) (hv : v ≠ 0) (hspan : S = Submodule.span K {v}) :
    Module.finrank K S = 1 := by
  have e : K ≃ₗ[K] S :=
    (LinearEquiv.toSpanNonzeroSingleton K V v hv).trans (LinearEquiv.ofEq _ _ hspan.symm)
  rw [← e.finrank_eq, Module.finrank_self]

theorem tauceti_sp4_unique_symplectic_form_proved (K : Type*) [Field K] (hchar : (2 : K) ≠ 0) :
    TauCeti.stdSymplecticBilinForm K 2 ∈
      TauCeti.Representation.alternatingInvariantForms (TauCeti.stdSymplecticRep K 2) ∧
    (TauCeti.stdSymplecticBilinForm K 2).Nondegenerate ∧
    TauCeti.Representation.symmetricInvariantForms (TauCeti.stdSymplecticRep K 2) = ⊥ ∧
    Module.finrank K (TauCeti.Representation.invariantForms (TauCeti.stdSymplecticRep K 2)) = 1 := by
  have hmem_inv : TauCeti.stdSymplecticBilinForm K 2 ∈
      TauCeti.Representation.invariantForms (TauCeti.stdSymplecticRep K 2) := by
    rw [TauCeti.Representation.mem_invariantForms, TauCeti.Representation.isInvariantForm_iff]
    intro g v w
    simp [TauCeti.stdSymplecticBilinForm_apply, Matrix.mulVec_mulVec]
  have halt : (TauCeti.stdSymplecticBilinForm K 2).IsAlt := TauCeti.isAlt_stdSymplecticBilinForm K 2
  have hne : TauCeti.stdSymplecticBilinForm K 2 ≠ 0 := by
    intro h0
    have := congrArg (fun f => f (Pi.single (Sum.inl 0) 1) (Pi.single (Sum.inr 0) 1)) h0
    simp [TauCeti.stdSymplecticBilinForm_apply, Matrix.J] at this
  refine ⟨TauCeti.Representation.mem_alternatingInvariantForms.mpr
            ⟨TauCeti.Representation.mem_invariantForms.mp hmem_inv, halt⟩,
          TauCeti.stdSymplecticBilinForm_nondegenerate K 2, ?_, ?_⟩
  · rw [eq_bot_iff]
    intro B hB
    rw [Submodule.mem_bot]
    obtain ⟨hBinv, hBsym⟩ := TauCeti.Representation.mem_symmetricInvariantForms.mp hB
    obtain ⟨c, rfl⟩ := sp4_invariantForm_eq_smul K hchar B
      (TauCeti.Representation.mem_invariantForms.mpr hBinv)
    have hsym := hBsym.eq (Pi.single (Sum.inl 0) 1) (Pi.single (Sum.inr 0) 1)
    simp [TauCeti.stdSymplecticBilinForm_apply, Matrix.J] at hsym
    have hc : c = 0 := by
      have h2c : (2 : K) * c = 0 := by linear_combination -hsym
      exact (mul_eq_zero.mp h2c).resolve_left hchar
    rw [hc, zero_smul]
  · have hspan : TauCeti.Representation.invariantForms (TauCeti.stdSymplecticRep K 2) =
        Submodule.span K {TauCeti.stdSymplecticBilinForm K 2} := by
      apply le_antisymm
      · intro B hB
        obtain ⟨c, rfl⟩ := sp4_invariantForm_eq_smul K hchar B hB
        exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
      · rw [Submodule.span_singleton_le_iff_mem]
        exact hmem_inv
    exact finrank_eq_one_of_span_eq (K := K) (V := LinearMap.BilinForm K ((Fin 2 ⊕ Fin 2) → K))
      _ _ hne hspan

/-! ### Theorem P2.5: Uniqueness of the Symmetric Orthogonal Form on $\mathrm{SL}_2 \times \mathrm{SL}_2$ -/

private lemma so4BilinForm_single (K : Type*) [Field K] (i j : Fin 4) :
    so4BilinForm K (Pi.single i (1 : K)) (Pi.single j (1 : K)) = so4Matrix K i j := by
  simp [so4BilinForm, Matrix.toBilin'_apply', Matrix.mulVec_single]

private lemma sl2_prod_invariantForm_eq_smul (K : Type*) [Field K]
    (B : LinearMap.BilinForm K (Fin 4 → K))
    (hB : B ∈ TauCeti.Representation.invariantForms (sl2ProdRep K)) :
    ∃ c : K, B = c • so4BilinForm K := by
  let e : Fin 4 → (Fin 4 → K) := fun i => Pi.single i (1 : K)
  let I2 : Matrix.SpecialLinearGroup (Fin 2) K := 1
  let E1 : Matrix.SpecialLinearGroup (Fin 2) K := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
  let E2 : Matrix.SpecialLinearGroup (Fin 2) K := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
  have hinv : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) K × Matrix.SpecialLinearGroup (Fin 2) K)
      (i j : Fin 4), B (kron2 g.1.1 g.2.1 *ᵥ e i) (kron2 g.1.1 g.2.1 *ᵥ e j) = B (e i) (e j) := by
    intro g i j
    exact TauCeti.Representation.IsInvariantForm.apply
      (TauCeti.Representation.mem_invariantForms.mp hB) g (e i) (e j)
  have aE1I : ∀ i : Fin 4, kron2 E1.1 I2.1 *ᵥ e i = ![e 0, e 1, e 0 + e 2, e 1 + e 3] i := by
    intro i; fin_cases i <;> ext k <;> fin_cases k <;>
      simp [kron2, E1, I2, e, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have aE2I : ∀ i : Fin 4, kron2 E2.1 I2.1 *ᵥ e i = ![e 0 + e 2, e 1 + e 3, e 2, e 3] i := by
    intro i; fin_cases i <;> ext k <;> fin_cases k <;>
      simp [kron2, E2, I2, e, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have aIE1 : ∀ i : Fin 4, kron2 I2.1 E1.1 *ᵥ e i = ![e 0, e 0 + e 1, e 2, e 2 + e 3] i := by
    intro i; fin_cases i <;> ext k <;> fin_cases k <;>
      simp [kron2, E1, I2, e, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have aIE2 : ∀ i : Fin 4, kron2 I2.1 E2.1 *ᵥ e i = ![e 0 + e 1, e 1, e 2 + e 3, e 3] i := by
    intro i; fin_cases i <;> ext k <;> fin_cases k <;>
      simp [kron2, E2, I2, e, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have h00 : B (e 0) (e 0) = 0 := by
    have := hinv (E1, I2) 0 2; rw [aE1I, aE1I] at this; simp at this; exact this
  have h01 : B (e 0) (e 1) = 0 := by
    have := hinv (E1, I2) 0 3; rw [aE1I, aE1I] at this; simp at this; exact this
  have h10 : B (e 1) (e 0) = 0 := by
    have := hinv (E1, I2) 1 2; rw [aE1I, aE1I] at this; simp at this; exact this
  have h11 : B (e 1) (e 1) = 0 := by
    have := hinv (E1, I2) 1 3; rw [aE1I, aE1I] at this; simp at this; exact this
  have h22 : B (e 2) (e 2) = 0 := by
    have := hinv (E2, I2) 2 0; rw [aE2I, aE2I] at this; simp at this; exact this
  have h23 : B (e 2) (e 3) = 0 := by
    have := hinv (E2, I2) 2 1; rw [aE2I, aE2I] at this; simp at this; exact this
  have h32 : B (e 3) (e 2) = 0 := by
    have := hinv (E2, I2) 3 0; rw [aE2I, aE2I] at this; simp at this; exact this
  have h33 : B (e 3) (e 3) = 0 := by
    have := hinv (E2, I2) 3 1; rw [aE2I, aE2I] at this; simp at this; exact this
  have h02 : B (e 0) (e 2) = 0 := by
    have := hinv (I2, E1) 0 3; rw [aIE1, aIE1] at this; simp at this; exact this
  have h20 : B (e 2) (e 0) = 0 := by
    have := hinv (I2, E1) 2 1; rw [aIE1, aIE1] at this; simp at this; exact this
  have h13 : B (e 1) (e 3) = 0 := by
    have := hinv (I2, E2) 1 2; rw [aIE2, aIE2] at this; simp at this; exact this
  have h31 : B (e 3) (e 1) = 0 := by
    have := hinv (I2, E2) 3 0; rw [aIE2, aIE2] at this; simp at this; exact this
  have h21 : B (e 2) (e 1) = -(B (e 0) (e 3)) := by
    have := hinv (E1, I2) 2 3; rw [aE1I, aE1I] at this
    simp only [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons,
      map_add, LinearMap.add_apply, h01] at this
    linear_combination this
  have h12 : B (e 1) (e 2) = -(B (e 0) (e 3)) := by
    have := hinv (I2, E1) 1 3; rw [aIE1, aIE1] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_three, Matrix.tail_cons,
      Matrix.head_cons, map_add, LinearMap.add_apply, h02] at this
    linear_combination this
  have h30 : B (e 3) (e 0) = B (e 0) (e 3) := by
    have := hinv (E1, I2) 3 2; rw [aE1I, aE1I] at this
    simp only [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons,
      map_add, LinearMap.add_apply, h10] at this
    linear_combination this - h12
  refine ⟨B (e 0) (e 3), ?_⟩
  have hmat : ∀ i j : Fin 4, B (e i) (e j) = B (e 0) (e 3) * so4BilinForm K (e i) (e j) := by
    intro i j
    rw [so4BilinForm_single]
    fin_cases i <;> fin_cases j <;>
      simp [so4Matrix, h00, h01, h02, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33]
  apply LinearMap.ext; intro v; apply LinearMap.ext; intro w
  have hv : v = ∑ i : Fin 4, v i • e i := by ext k; simp [e, Pi.single_apply]
  have hw : w = ∑ j : Fin 4, w j • e j := by ext k; simp [e, Pi.single_apply]
  rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, hv, hw]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hmat j i]; ring

theorem tauceti_sl2_prod_unique_orthogonal_form_proved (K : Type*) [Field K] (hchar : (2 : K) ≠ 0) :
    so4BilinForm K ∈ TauCeti.Representation.symmetricInvariantForms (sl2ProdRep K) ∧
    (so4BilinForm K).Nondegenerate ∧
    TauCeti.Representation.alternatingInvariantForms (sl2ProdRep K) = ⊥ ∧
    Module.finrank K (TauCeti.Representation.invariantForms (sl2ProdRep K)) = 1 := by
  have hS_inv : ∀ (A B : Matrix (Fin 2) (Fin 2) K),
      (kron2 A B).transpose * so4Matrix K * kron2 A B = (A.det * B.det) • so4Matrix K := by
    intro A B
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [kron2, so4Matrix, Matrix.mul_apply, Fin.sum_univ_four, Matrix.det_fin_two] <;> ring
  have hmem_inv : so4BilinForm K ∈ TauCeti.Representation.invariantForms (sl2ProdRep K) := by
    rw [TauCeti.Representation.mem_invariantForms, TauCeti.Representation.isInvariantForm_iff]
    intro g v w
    simp only [so4BilinForm, sl2ProdRep, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.toLin'_apply,
      Matrix.toBilin'_apply']
    have h1 : dotProduct (kron2 g.1.1 g.2.1 *ᵥ v) (so4Matrix K *ᵥ (kron2 g.1.1 g.2.1 *ᵥ w)) =
        dotProduct v (((kron2 g.1.1 g.2.1).transpose * so4Matrix K * kron2 g.1.1 g.2.1) *ᵥ w) := by
      let M := kron2 g.1.1 g.2.1
      calc (M *ᵥ v) ⬝ᵥ (so4Matrix K *ᵥ (M *ᵥ w))
          = (v ᵥ* Mᵀ) ⬝ᵥ (so4Matrix K *ᵥ (M *ᵥ w)) := by rw [Matrix.vecMul_transpose]
        _ = ((v ᵥ* Mᵀ) ᵥ* so4Matrix K) ⬝ᵥ (M *ᵥ w) := by rw [Matrix.dotProduct_mulVec]
        _ = (v ᵥ* (Mᵀ * so4Matrix K)) ⬝ᵥ (M *ᵥ w) := by rw [Matrix.vecMul_vecMul]
        _ = ((v ᵥ* (Mᵀ * so4Matrix K)) ᵥ* M) ⬝ᵥ w := by rw [Matrix.dotProduct_mulVec]
        _ = (v ᵥ* (Mᵀ * so4Matrix K * M)) ⬝ᵥ w := by rw [Matrix.vecMul_vecMul]
        _ = v ⬝ᵥ ((Mᵀ * so4Matrix K * M) *ᵥ w) := by rw [← Matrix.dotProduct_mulVec]
    have hmul := hS_inv g.1.1 g.2.1
    rw [g.1.2, g.2.2, mul_one, one_smul] at hmul
    rw [h1, hmul]
  have hsym : (so4BilinForm K).IsSymm := ⟨fun v w => by
    simp [so4BilinForm, so4Matrix, Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, Fin.sum_univ_four]
    ring⟩
  have hsep : (so4BilinForm K).SeparatingLeft := by
    intro v hv
    ext i
    have h0 := hv (Pi.single 3 1); have h1 := hv (Pi.single 2 1)
    have h2 := hv (Pi.single 1 1); have h3 := hv (Pi.single 0 1)
    simp [so4BilinForm, so4Matrix, Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, Fin.sum_univ_four] at h0 h1 h2 h3
    fin_cases i <;> simp [h0, h1, h2, h3]
  have hnondeg : (so4BilinForm K).Nondegenerate :=
    ⟨hsep, fun w hw => hsep w (fun v => by rw [hsym.eq]; exact hw v)⟩
  have hne : so4BilinForm K ≠ 0 := by
    intro h0
    have := congrArg (fun f => f (Pi.single 0 1) (Pi.single 3 1)) h0
    simp [so4BilinForm_single, so4Matrix] at this
  refine ⟨TauCeti.Representation.mem_symmetricInvariantForms.mpr
            ⟨TauCeti.Representation.mem_invariantForms.mp hmem_inv, hsym⟩, hnondeg, ?_, ?_⟩
  · rw [eq_bot_iff]
    intro B hB
    rw [Submodule.mem_bot]
    obtain ⟨hBinv, hBalt⟩ := TauCeti.Representation.mem_alternatingInvariantForms.mp hB
    obtain ⟨c, rfl⟩ := sl2_prod_invariantForm_eq_smul K B
      (TauCeti.Representation.mem_invariantForms.mpr hBinv)
    have halt := hBalt.self_eq_zero (Pi.single 0 1 + Pi.single 3 1)
    simp [so4BilinForm, so4Matrix, Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, Fin.sum_univ_four] at halt
    have h2c : (2 : K) * c = 0 := by linear_combination halt
    have hc : c = 0 := (mul_eq_zero.mp h2c).resolve_left hchar
    rw [hc, zero_smul]
  · have hspan : TauCeti.Representation.invariantForms (sl2ProdRep K) =
        Submodule.span K {so4BilinForm K} := by
      apply le_antisymm
      · intro B hB
        obtain ⟨c, rfl⟩ := sl2_prod_invariantForm_eq_smul K B hB
        exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
      · rw [Submodule.span_singleton_le_iff_mem]
        exact hmem_inv
    exact finrank_eq_one_of_span_eq (K := K) (V := LinearMap.BilinForm K (Fin 4 → K))
      _ _ hne hspan

/-! ### Theorem P2.6: $5$-Dimensional Primitive Exterior Square $W = \bigwedge^2_0 V$ -/

private def primExt2Equiv (K : Type*) [Field K] : primitiveExt2 K ≃ₗ[K] (Fin 5 → K) where
  toFun v := ![v.1 0, v.1 1, v.1 2, v.1 3, v.1 5]
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl
  invFun w := ⟨![w 0, w 1, w 2, w 3, -w 1, w 4], by
    change symplecticContraction K ![w 0, w 1, w 2, w 3, -w 1, w 4] = 0
    simp [symplecticContraction]⟩
  left_inv v := by
    apply Subtype.ext
    have hv : v.1 1 + v.1 4 = 0 := v.2
    ext i
    fin_cases i <;> simp
    linear_combination -hv
  right_inv w := by ext i; fin_cases i <;> simp

theorem tauceti_primitive_exterior_square_W_proved (K : Type*) [Field K] :
    Module.finrank K (primitiveExt2 K) = 5 ∧
    (∀ (g : Matrix.symplecticGroup (Fin 2) K) (v : Fin 6 → K),
      symplecticContraction K (ext2Matrix g.1 *ᵥ v) = symplecticContraction K v) ∧
    (∀ (g : Matrix.symplecticGroup (Fin 2) K) (v : Fin 6 → K),
      v ∈ primitiveExt2 K → ext2Matrix g.1 *ᵥ v ∈ primitiveExt2 K) ∧
    ext2Matrix (-1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K) = 1 := by
  have hcontr : ∀ (g : Matrix.symplecticGroup (Fin 2) K) (v : Fin 6 → K),
      symplecticContraction K (ext2Matrix g.1 *ᵥ v) = symplecticContraction K v := by
    intro g v
    have hgtJg : g.1.transpose * Matrix.J (Fin 2) K * g.1 = Matrix.J (Fin 2) K :=
      SymplecticGroup.mem_iff'.mp g.2
    have hentry : ∀ p q : Fin 2 ⊕ Fin 2,
        (g.1.transpose * Matrix.J (Fin 2) K * g.1) p q = Matrix.J (Fin 2) K p q :=
      fun p q => congr_fun (congr_fun hgtJg p) q
    have hcol : ∀ j : Fin 6,
        ext2Matrix g.1 1 j + ext2Matrix g.1 4 j = (if j = 1 ∨ j = 4 then 1 else 0) := by
      intro j
      have hJ : (g.1.transpose * Matrix.J (Fin 2) K * g.1) (ext2Pair j).1 (ext2Pair j).2 =
          Matrix.J (Fin 2) K (ext2Pair j).1 (ext2Pair j).2 :=
        hentry (ext2Pair j).1 (ext2Pair j).2
      fin_cases j <;>
        simp [ext2Matrix, ext2Pair, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type,
          Fin.sum_univ_two] at hJ ⊢ <;>
        linear_combination -hJ
    simp only [symplecticContraction, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct,
      ← Finset.sum_add_distrib, ← add_mul, hcol]
    simp [Fin.sum_univ_six]
  refine ⟨?_, hcontr, ?_, ?_⟩
  · rw [(primExt2Equiv K).finrank_eq, Module.finrank_fin_fun]
  · intro g v hv
    change symplecticContraction K (ext2Matrix g.1 *ᵥ v) = 0
    rw [hcontr g v]
    exact hv
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [ext2Matrix, ext2Pair]

/-! ### Theorem P2.7: Projective-to-Character-Twist Descent -/

theorem tauceti_projective_twist_descent_proved
    {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [Nontrivial V]
    (H : Subgroup G) [H.Normal]
    (ρ₁ ρ₂ : Representation K G V)
    (hschur : ∀ T : V →ₗ[K] V,
      (∀ h ∈ H, T.comp (ρ₁ h) = (ρ₁ h).comp T) → ∃ c : K, T = c • LinearMap.id)
    (A : V ≃ₗ[K] V)
    (hA : ∀ h ∈ H, A.toLinearMap.comp (ρ₁ h) = (ρ₂ h).comp A.toLinearMap) :
    ∃! χ : G →* Kˣ,
      (∀ h ∈ H, χ h = 1) ∧
      (∀ g : G, A.toLinearMap.comp (Representation.charTwist χ ρ₁ g) =
        (ρ₂ g).comp A.toLinearMap) := by
  let T : G → (V →ₗ[K] V) := fun g =>
    A.symm.toLinearMap.comp ((ρ₂ g).comp (A.toLinearMap.comp (ρ₁ g⁻¹)))
  have hT_comm : ∀ (g : G) (h : G), h ∈ H → T g ∘ₗ ρ₁ h = ρ₁ h ∘ₗ T g := by
    intro g h hh
    have hconj : g⁻¹ * h * g ∈ H := by
      have := Subgroup.Normal.conj_mem' (inferInstance : H.Normal) h hh g
      simpa [mul_assoc] using this
    ext v
    have h1 := LinearMap.congr_fun (hA (g⁻¹ * h * g) hconj) (ρ₁ g⁻¹ v)
    have h2 := LinearMap.congr_fun (hA h hh) (A.symm (ρ₂ g (A (ρ₁ g⁻¹ v))))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, T] at h1 h2 ⊢
    have hr1 : ρ₁ (g⁻¹ * h * g) (ρ₁ g⁻¹ v) = ρ₁ g⁻¹ (ρ₁ h v) := by
      simp only [← Module.End.mul_apply, ← map_mul, mul_assoc, mul_inv_cancel, mul_one]
    have hr2 : ρ₂ g (ρ₂ (g⁻¹ * h * g) (A (ρ₁ g⁻¹ v))) = ρ₂ h (ρ₂ g (A (ρ₁ g⁻¹ v))) := by
      simp only [← Module.End.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel, one_mul]
    rw [← hr1, h1, hr2]
    have h2' : A (ρ₁ h (A.symm (ρ₂ g (A (ρ₁ g⁻¹ v))))) = ρ₂ h (ρ₂ g (A (ρ₁ g⁻¹ v))) := by
      simpa [LinearEquiv.apply_symm_apply] using h2
    rw [← h2', LinearEquiv.symm_apply_apply]
  have hscalar : ∀ g : G, ∃ c : K, T g = c • LinearMap.id :=
    fun g => hschur (T g) (hT_comm g)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hT_ne_zero : ∀ g : G, T g v₀ ≠ 0 := by
    intro g h0
    have h1 : ρ₂ g (A (ρ₁ g⁻¹ v₀)) = 0 := by
      have := congrArg A h0
      simpa [T] using this
    have h2 : A (ρ₁ g⁻¹ v₀) = 0 := by
      have := congrArg (ρ₂ g⁻¹) h1
      simpa [← Module.End.mul_apply, ← map_mul] using this
    have h3 : ρ₁ g⁻¹ v₀ = 0 := by
      have := congrArg A.symm h2
      simpa using this
    have h4 : v₀ = 0 := by
      have := congrArg (ρ₁ g) h3
      simpa [← Module.End.mul_apply, ← map_mul] using this
    exact hv₀ h4
  have hne : ∀ g : G, Classical.choose (hscalar g) ≠ 0 := by
    intro g hc0
    have hspec := Classical.choose_spec (hscalar g)
    have : T g v₀ = 0 := by rw [hspec, hc0, zero_smul]; rfl
    exact hT_ne_zero g this
  let cVal : G → K := fun g => Classical.choose (hscalar g)
  have hcVal : ∀ g : G, T g = cVal g • LinearMap.id := fun g => Classical.choose_spec (hscalar g)
  have hc_mul : ∀ g₁ g₂ : G, cVal (g₁ * g₂) = cVal g₁ * cVal g₂ := by
    intro g₁ g₂
    have hcomp : T (g₁ * g₂) v₀ = (cVal g₁ * cVal g₂) • v₀ := by
      have hT2 : ρ₂ g₂ (A (ρ₁ g₂⁻¹ (ρ₁ g₁⁻¹ v₀))) = cVal g₂ • A (ρ₁ g₁⁻¹ v₀) := by
        have := congrArg (fun f => A (f (ρ₁ g₁⁻¹ v₀))) (hcVal g₂)
        simpa [T, LinearEquiv.apply_symm_apply] using this
      have hT1 : A.symm (ρ₂ g₁ (A (ρ₁ g₁⁻¹ v₀))) = cVal g₁ • v₀ := by
        have := LinearMap.congr_fun (hcVal g₁) v₀
        simpa [T] using this
      calc
        T (g₁ * g₂) v₀
          = A.symm (ρ₂ g₁ (ρ₂ g₂ (A (ρ₁ g₂⁻¹ (ρ₁ g₁⁻¹ v₀))))) := by
              simp [T, _root_.mul_inv_rev, map_mul]
        _ = A.symm (ρ₂ g₁ (cVal g₂ • A (ρ₁ g₁⁻¹ v₀))) := by rw [hT2]
        _ = cVal g₂ • A.symm (ρ₂ g₁ (A (ρ₁ g₁⁻¹ v₀))) := by simp
        _ = cVal g₂ • (cVal g₁ • v₀) := by rw [hT1]
        _ = (cVal g₁ * cVal g₂) • v₀ := by rw [smul_smul, mul_comm]
    have h12 : T (g₁ * g₂) v₀ = cVal (g₁ * g₂) • v₀ := by
      simpa using LinearMap.congr_fun (hcVal (g₁ * g₂)) v₀
    rw [h12] at hcomp
    exact smul_left_injective K hv₀ hcomp
  let χ : G →* Kˣ :=
    { toFun := fun g => Units.mk0 (cVal g) (hne g)
      map_one' := by
        apply Units.ext
        have h1 : T 1 v₀ = v₀ := by simp [T]
        have h2 : T 1 v₀ = cVal 1 • v₀ := by simpa using LinearMap.congr_fun (hcVal 1) v₀
        rw [h2] at h1
        exact smul_left_injective K hv₀ (by simpa using h1)
      map_mul' := fun g₁ g₂ => Units.ext (hc_mul g₁ g₂) }
  refine ⟨χ, ⟨?_, ?_⟩, ?_⟩
  · intro h hh
    apply Units.ext
    have hTh : T h v₀ = v₀ := by
      have := LinearMap.congr_fun (hA h hh) (ρ₁ h⁻¹ v₀)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, T] at this ⊢
      rw [← this, LinearEquiv.symm_apply_apply]
      simp [← Module.End.mul_apply, ← map_mul]
    have h2 : T h v₀ = cVal h • v₀ := by simpa using LinearMap.congr_fun (hcVal h) v₀
    rw [h2] at hTh
    change cVal h = 1
    exact smul_left_injective K hv₀ (by simpa using hTh)
  · intro g
    ext v
    have hTg := congrArg (fun f => A (f (ρ₁ g v))) (hcVal g)
    have hcancel : ρ₁ g⁻¹ (ρ₁ g v) = v := by simp [← Module.End.mul_apply, ← map_mul]
    simp only [T, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.smul_apply, LinearMap.id_apply, map_smul, hcancel] at hTg
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.charTwist_apply_apply,
      χ, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, map_smul]
    exact hTg.symm
  · rintro χ' ⟨_, hχ'⟩
    ext g
    have h1 := LinearMap.congr_fun (hχ' g) (ρ₁ g⁻¹ v₀)
    have h2 : A (cVal g • v₀) = ρ₂ g (A (ρ₁ g⁻¹ v₀)) := by
      have := congrArg (fun f => A (f v₀)) (hcVal g)
      simpa [T, LinearEquiv.apply_symm_apply] using this.symm
    have hcancel : ρ₁ g (ρ₁ g⁻¹ v₀) = v₀ := by simp [← Module.End.mul_apply, ← map_mul]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.charTwist_apply_apply,
      hcancel] at h1
    rw [← h2] at h1
    have h3 : (χ' g : K) • v₀ = cVal g • v₀ := A.injective (by simpa [map_smul] using h1)
    change (χ' g : K) = cVal g
    exact smul_left_injective K hv₀ h3

/-! ### Theorem P2.8: Sign-Character Block-Swap Self-Twist -/

theorem tauceti_clifford_index2_self_twist_proved
    {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    (H : Subgroup G)
    (η : G →* Kˣ)
    (hη_mem : ∀ g ∈ H, (η g : K) = 1)
    (hη_nmem : ∀ g, g ∉ H → (η g : K) = -1)
    (ρ : Representation K G V)
    (W₁ W₂ : Submodule K V) (hcompl : IsCompl W₁ W₂)
    (hH_W₁ : ∀ h ∈ H, ∀ v ∈ W₁, ρ h v ∈ W₁)
    (hH_W₂ : ∀ h ∈ H, ∀ v ∈ W₂, ρ h v ∈ W₂)
    (hswap₁ : ∀ g, g ∉ H → ∀ v ∈ W₁, ρ g v ∈ W₂)
    (hswap₂ : ∀ g, g ∉ H → ∀ v ∈ W₂, ρ g v ∈ W₁) :
    ∃ Φ : V ≃ₗ[K] V,
      ∀ g : G, Φ.toLinearMap.comp (ρ g) =
        (Representation.charTwist η ρ g).comp Φ.toLinearMap := by
  let e : (W₁ × W₂) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl W₁ W₂ hcompl
  let flip : (W₁ × W₂) ≃ₗ[K] (W₁ × W₂) :=
    { toFun := fun p => (p.1, -p.2)
      invFun := fun p => (p.1, -p.2)
      left_inv := fun ⟨_, _⟩ => by simp
      right_inv := fun ⟨_, _⟩ => by simp
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ => by simp [add_comm]
      map_smul' := fun _ ⟨_, _⟩ => by simp }
  let Φ : V ≃ₗ[K] V := e.symm.trans (flip.trans e)
  have hΦ_W₁ : ∀ v : W₁, Φ (v : V) = (v : V) := by
    intro v
    have he : e (v, 0) = (v : V) := by simp [e]
    have hsym : e.symm (v : V) = (v, 0) := by rw [← he, e.symm_apply_apply]
    simp [Φ, hsym, flip, he]
  have hΦ_W₂ : ∀ v : W₂, Φ (v : V) = -(v : V) := by
    intro v
    have he : e (0, v) = (v : V) := by simp [e]
    have hsym : e.symm (v : V) = (0, v) := by rw [← he, e.symm_apply_apply]
    simp [Φ, hsym, flip, e]
  refine ⟨Φ, ?_⟩
  intro g
  ext v
  obtain ⟨⟨v₁, v₂⟩, rfl⟩ := e.surjective v
  have hv : e (v₁, v₂) = (v₁ : V) + (v₂ : V) := rfl
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.charTwist_apply_apply, hv]
  by_cases hg : g ∈ H
  · let u₁ : W₁ := ⟨ρ g v₁, hH_W₁ g hg v₁.1 v₁.2⟩
    let u₂ : W₂ := ⟨ρ g v₂, hH_W₂ g hg v₂.1 v₂.2⟩
    have h1 : Φ (ρ g v₁) = ρ g v₁ := hΦ_W₁ u₁
    have h2 : Φ (ρ g v₂) = -(ρ g v₂) := hΦ_W₂ u₂
    rw [map_add, map_add, h1, h2, map_add, hΦ_W₁ v₁, hΦ_W₂ v₂, hη_mem g hg, one_smul, map_add, map_neg]
  · let u₂ : W₂ := ⟨ρ g v₁, hswap₁ g hg v₁.1 v₁.2⟩
    let u₁ : W₁ := ⟨ρ g v₂, hswap₂ g hg v₂.1 v₂.2⟩
    have h1 : Φ (ρ g v₁) = -(ρ g v₁) := hΦ_W₂ u₂
    have h2 : Φ (ρ g v₂) = ρ g v₂ := hΦ_W₁ u₁
    rw [map_add, map_add, h1, h2, map_add, hΦ_W₁ v₁, hΦ_W₂ v₂, hη_nmem g hg, neg_one_smul,
        map_add, map_neg]
    abel

end SiegelHilbert118TauCeti
end
end
