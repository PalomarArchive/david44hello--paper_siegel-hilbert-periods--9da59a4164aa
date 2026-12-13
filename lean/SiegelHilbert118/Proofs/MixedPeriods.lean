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
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace SiegelHilbert118
open Matrix Finset

/-- Theorem 5, Lemma 7.1 and Corollary 7.3. On the joint Levi image J the base
adjoint operator has weights in {-1,0,1}. Higher weight vectors generate the
automorphic part as an ideal. The orbit tangent inclusion, smooth generic fiber
bound, algebraic generation, one-motive formula, torsor bounds and relative
reduction are inputs. We deduce separation, finite-base independence, both
tower equalities and the mixed bound. -/
theorem mixed_period_inequality
    {K F L H Y : Type} [Field K] [CharZero K] [Field F] [Algebra K F] [Field L] [CharZero L]
    [Field H] [CharZero H] [AddCommGroup Y] [Module H Y] (B C : IntermediateField K F) {s b u c m N : ℕ}
    (x : Fin s → F) (generate : Algebra.IsAlgebraic (Algebra.adjoin B (Set.range x)) F)
    (J : Submodule H ((Fin s → H) × Y)) (surj : ∀ a, ∃ y, (a, y) ∈ J)
    (D : Module.End H (Fin s → H)) (δ : Module.End H Y)
    (joint : ∀ a y, (a, y) ∈ J → (D a, δ y) ∈ J) (small : ∀ y, δ (δ (δ y)) = δ y)
    (ad : (Fin s → H) →ₗ[H] Module.End H (Fin s → H))
    (ideal : ∀ a, (a, 0) ∈ J → ∀ v, (ad v a, 0) ∈ J)
    (large : ∀ U : Submodule H (Fin s → H), (∀ a ∈ U, ∀ v, ad v a ∈ U) →
      (∀ a (t : H), D a = t • a → t ^ 3 ≠ t → a ∈ U) → U = ⊤)
    (ρ : (Fin s → H) →ₗ[H] Matrix (Fin N) (Fin N) H) (faithful : Function.Injective ρ)
    (P Q : Matrix (Fin N) (Fin N) H) (inv : P * Q = 1)
    (W : Submodule H (Matrix (Fin N) (Fin N) H))
    (orbit : ∀ a, (a, 0) ∈ J → ρ a * P ∈ W)
    (smooth : (Module.finrank H W : Cardinal) ≤ Algebra.trdeg B F)
    (base : Algebra.trdeg K B = ↑b)
    (torsor : Algebra.trdeg K F ≤ ↑u) (fiber : u ≤ b + s)
    (quotient : c ≤ u) (upper : Algebra.trdeg K C ≤ ↑c)
    (relative : Algebra.trdeg C F ≤ ↑(u - c))
    (reduce : Algebra.trdeg K C = ↑c → (m : Cardinal) ≤ Algebra.trdeg ℚ L) :
    (∀ a, (a, 0) ∈ J) ∧ (s ≤ Module.finrank H W) ∧
    IsTranscendenceBasis B x ∧ Algebra.trdeg B F = ↑s ∧ Algebra.trdeg K F = ↑u ∧ u = b + s ∧
    Algebra.trdeg K C = ↑c ∧ Algebra.trdeg C F = ↑(u - c) ∧
    (m : Cardinal) ≤ Algebra.trdeg ℚ L := by
  -- The polynomial X³-X kills the comparison factor but detects the large weights.
  let U : Submodule H (Fin s → H) := J.comap (LinearMap.inl H (Fin s → H) Y)
  have full : U = ⊤ := by
    apply large U ideal
    intro a t ha ht
    obtain ⟨y, hy⟩ := surj a
    have diff := J.sub_mem (joint _ _ (joint _ _ (joint _ _ hy))) (joint _ _ hy)
    rw [Prod.mk_sub_mk, small, sub_self, ha, map_smul, ha, map_smul, map_smul, ha,
        smul_smul, smul_smul, ← sub_smul] at diff
    have nz : t * t * t - t ≠ 0 := sub_ne_zero.mpr (by simpa [pow_succ] using ht)
    have scaled := J.smul_mem (t * t * t - t)⁻¹ diff
    change (a, (0 : Y)) ∈ J
    simpa only [Prod.smul_mk, smul_zero, inv_smul_smul₀ nz] using scaled
  have vertical : ∀ a, (a, 0) ∈ J := fun a => show a ∈ U by rw [full]; trivial
  -- The orbit differential at P is injective since P has a right inverse.
  let act : (Fin s → H) →ₗ[H] W :=
    { toFun := fun a => ⟨ρ a * P, orbit a (vertical a)⟩
      map_add' := fun a b => Subtype.ext (by
        change ρ (a + b) * P = ρ a * P + ρ b * P
        rw [map_add, Matrix.add_mul])
      map_smul' := fun t a => Subtype.ext (by
        change ρ (t • a) * P = t • (ρ a * P)
        rw [map_smul, Matrix.smul_mul]) }
  have inj : Function.Injective act := by
    intro a a' eq
    have h := congrArg (fun v : W => v.val * Q) eq
    change ρ a * P * Q = ρ a' * P * Q at h
    apply faithful
    simpa only [Matrix.mul_assoc, inv, Matrix.mul_one] using h
  have rank : s ≤ Module.finrank H W := by
    simpa only [Module.finrank_pi, Fintype.card_fin] using LinearMap.finrank_le_finrank_of_injective inj
  have lb : Cardinal.mk (Fin s) ≤ Algebra.trdeg B F := by
    rw [Cardinal.mk_fintype, Fintype.card_fin]
    exact (Nat.cast_le.mpr rank).trans smooth
  have basis := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite B x lb
  have overB : Algebra.trdeg B F = ↑s := by
    simpa only [Cardinal.mk_fintype, Fintype.card_fin] using basis.cardinalMk_eq_trdeg.symm
  have total : Algebra.trdeg K F = ↑(b + s) := by
    rw [← trdeg_add_eq K B (A := F), base, overB, Nat.cast_add]
  have size : u = b + s := le_antisymm fiber (Nat.cast_le.mp (total.symm.trans_le torsor))
  rw [← size] at total
  -- Both addends are finite. Equality in their sum forces equality in each bound.
  obtain ⟨a, ha⟩ := Cardinal.lt_aleph0.mp (upper.trans_lt Cardinal.natCast_lt_aleph0)
  obtain ⟨z, hz⟩ := Cardinal.lt_aleph0.mp (relative.trans_lt Cardinal.natCast_lt_aleph0)
  have tower := trdeg_add_eq K C (A := F)
  rw [ha, hz, total, ← Nat.cast_add] at tower
  have sum : a + z = u := Nat.cast_injective tower
  have ca : a ≤ c := Nat.cast_le.mp (ha.symm.trans_le upper)
  have cz : z ≤ u - c := Nat.cast_le.mp (hz.symm.trans_le relative)
  have eqC : Algebra.trdeg K C = ↑c := ha.trans (congrArg _ (show a = c by omega))
  exact ⟨vertical, rank, basis, overB, total, size, eqC,
    hz.trans (congrArg _ (show z = u - c by omega)), reduce eqC⟩

end SiegelHilbert118
end
end
