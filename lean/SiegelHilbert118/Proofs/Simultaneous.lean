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
import SiegelHilbert118.Proofs.Section6_HilbertAsai
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace SiegelHilbert118
open Matrix Finset

section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {r : ℕ}

/-- Project after imposing zero on a set of factors and on the Tate coordinate. -/
private def restrictedProjection (A : Submodule K (K × (Fin r → V)))
    (i : Fin r) (T : Finset (Fin r)) : Submodule K V where
  carrier := {v | ∃ x : Fin r → V, (0, x) ∈ A ∧ x i = v ∧ ∀ j ∈ T, x j = 0}
  zero_mem' := ⟨0, A.zero_mem, rfl, fun _ _ => rfl⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl, htx⟩ ⟨y, hy, rfl, hty⟩
    refine ⟨x + y, ?_, rfl, fun j hj => ?_⟩
    · simpa only [Prod.mk_add_mk, zero_add] using A.add_mem hx hy
    · rw [Pi.add_apply, htx j hj, hty j hj, add_zero]
  smul_mem' := by
    rintro c _ ⟨x, hx, rfl, htx⟩
    refine ⟨c • x, ?_, rfl, fun j hj => ?_⟩
    · simpa only [Prod.smul_mk, smul_zero] using A.smul_mem c hx
    · rw [Pi.smul_apply, htx j hj, smul_zero]

private lemma assemble (A : Submodule K (K × (Fin r → V)))
    (tate : ∃ x ∈ A, x.1 ≠ 0)
    (h : ∀ (i : Fin r) (T : Finset (Fin r)), i ∉ T → restrictedProjection A i T = ⊤) :
    A = ⊤ := by
  have all : ∀ f : Fin r → V, ((0 : K), f) ∈ A := by
    intro f
    have each : ∀ i : Fin r, ((0 : K), Pi.single i (f i)) ∈ A := by
      intro i
      have hi : f i ∈ restrictedProjection A i (univ.erase i) := by
        rw [h i _ (notMem_erase _ _)]
        trivial
      obtain ⟨x, hx, hxi, other⟩ := hi
      have eq : x = Pi.single i (f i) := by
        funext j
        by_cases hj : j = i
        · subst j; simp [hxi]
        · rw [Pi.single_eq_of_ne hj, other j (mem_erase.mpr ⟨hj, mem_univ _⟩)]
      rwa [← eq]
    have eq : (∑ i : Fin r, ((0, Pi.single i (f i)) : K × (Fin r → V))) = (0, f) := by
      let ι := LinearMap.inr K K (Fin r → V)
      change (∑ i : Fin r, ι (Pi.single i (f i))) = ι f
      rw [← map_sum]
      congr 1
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [← eq]
    exact A.sum_mem fun i _ => each i
  obtain ⟨⟨c, f⟩, hc, nz⟩ := tate
  change c ≠ 0 at nz
  rw [eq_top_iff]
  rintro ⟨a, y⟩ _
  have hz : (c, (0 : Fin r → V)) ∈ A := by
    simpa using A.sub_mem hc (all f)
  have ha : (a, (0 : Fin r → V)) ∈ A := by
    simpa only [Prod.smul_mk, smul_zero, smul_eq_mul, div_mul_cancel₀ a nz] using
      A.smul_mem (a / c) hz
  simpa using A.add_mem ha (all y)

private lemma fill_projection
    (br : V →ₗ[K] V →ₗ[K] V)
    (simple : ∀ U : Submodule K V, (∀ v ∈ U, ∀ w, br w v ∈ U) → U = ⊥ ∨ U = ⊤)
    (A : Submodule K (K × (Fin r → V))) (i : Fin r) (T : Finset (Fin r))
    (stable : ∀ x ∈ A, ∀ w : V, ∃ y : Fin r → V, y i = w ∧
      (0, fun j => br (y j) (x.2 j)) ∈ A)
    (nonzero : ∃ v ∈ restrictedProjection A i T, v ≠ 0) :
    restrictedProjection A i T = ⊤ := by
  apply (simple _ ?_).resolve_left
  · obtain ⟨v, hv, nv⟩ := nonzero
    intro h
    rw [h] at hv
    exact nv (by simpa using hv)
  · rintro _ ⟨x, hx, rfl, ht⟩ w
    obtain ⟨y, hy, hxy⟩ := stable (0, x) hx w
    refine ⟨fun j => br (y j) (x j), hxy, by simp only [hy], fun j hj => ?_⟩
    simp only [ht j hj, map_zero]

/-- Pairwise separation suffices. At each insertion, bracket a vector killed on
the old set with one killed at the new coordinate, then use simplicity again. -/
private lemma simultaneousProjection
    (br : V →ₗ[K] V →ₗ[K] V)
    (centerless : ∀ v ≠ 0, ∃ w, br w v ≠ 0)
    (simple : ∀ U : Submodule K V, (∀ v ∈ U, ∀ w, br w v ∈ U) → U = ⊥ ∨ U = ⊤)
    (A : Submodule K (K × (Fin r → V)))
    (proj : ∀ i v, ∃ x ∈ A, x.2 i = v)
    (separate : ∀ i j, i ≠ j → ∃ x ∈ A, x.2 i ≠ 0 ∧ x.2 j = 0)
    (closed : ∀ x ∈ A, ∀ y ∈ A, (0, fun i => br (y.2 i) (x.2 i)) ∈ A)
    (i : Fin r) (v : V) (nv : v ≠ 0) (T : Finset (Fin r)) (hi : i ∉ T) :
    restrictedProjection A i T = ⊤ := by
  have stable : ∀ x ∈ A, ∀ w : V, ∃ y : Fin r → V, y i = w ∧
      (0, fun j => br (y j) (x.2 j)) ∈ A := by
    intro x hx w
    obtain ⟨y, hy, hyi⟩ := proj i w
    exact ⟨y.2, hyi, closed x hx y hy⟩
  induction T using Finset.induction_on with
  | empty =>
    apply fill_projection br simple A i ∅ stable
    obtain ⟨x, hx, hi'⟩ := proj i v
    obtain ⟨w, hw⟩ := centerless v nv
    obtain ⟨y, hy, hxy⟩ := stable x hx w
    exact ⟨br w v, ⟨_, hxy, by simp only [hy, hi'], by simp⟩, hw⟩
  | @insert j T _ ih =>
    rw [mem_insert, not_or] at hi
    apply fill_projection br simple A i _ stable
    obtain ⟨x, hx, hxi, hxj⟩ := separate i j hi.1
    obtain ⟨w, hw⟩ := centerless (x.2 i) hxi
    have mem : w ∈ restrictedProjection A i T := by rw [ih hi.2]; trivial
    obtain ⟨y, hy, hyi, ht⟩ := mem
    refine ⟨br w (x.2 i), ⟨fun k => br (y k) (x.2 k), closed x hx (0, y) hy,
      by simp only [hyi], ?_⟩, hw⟩
    intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · simp only [hxj, map_zero]
    · simp [ht k hk]

end

/-- Theorems 1 and 4, in common Lie coordinates. Lie data are faithful on
the comparison class at primes in S (only 2 for the general rational Asai case). Monodromy has full simple projections with no pairwise graph and a Tate
direction. The normal Hodge algebra has nonzero projections. A dyadic period lower
bound suffices for the lower inequality. Exact period degrees also need torsor and
ambient upper bounds, as in the matching-packet, eligible Shimura and quadratic cases. -/
theorem all_prime_periods
    {K V G E : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Group G] [Field E] [Algebra K E]
    {r n : ℕ} (hr : 0 < r)
    (br : V →ₗ[K] V →ₗ[K] V)
    (shape : (n = 10 ∧ ∃ e : V →ₗ[K] Matrix (Fin 4) (Fin 4) K, Function.Injective e ∧
        (∀ x y, e (br x y) = e x * e y - e y * e x) ∧
        ∀ X, X ∈ LinearMap.range e ↔ X.transpose * symplecticJ K + symplecticJ K * X = 0) ∨
      (n = 3 ∧ ∃ e : V →ₗ[K] Matrix (Fin 2) (Fin 2) K, Function.Injective e ∧
        (∀ x y, e (br x y) = e x * e y - e y * e x) ∧
        ∀ X, X ∈ LinearMap.range e ↔ Matrix.trace X = 0))
    (centerless : ∀ v ≠ 0, ∃ w, br w v ≠ 0)
    (simple : ∀ U : Submodule K V, (∀ v ∈ U, ∀ w, br w v ∈ U) → U = ⊥ ∨ U = ⊤)
    (S : Set ℕ) (connected : Set (Subgroup G)) (mt : Subgroup G) (mono : ℕ → Subgroup G)
    (coord : Subgroup G → Submodule K (K × (Fin r → V)))
    (faithful : Set.InjOn coord connected)
    (hmt : mt ∈ connected) (hmono : ∀ p, Nat.Prime p → p ∈ S → mono p ∈ connected)
    (hodge : ∃ x ∈ coord mt, x.1 ≠ 0 ∧ ∀ i, x.2 i ≠ 0)
    (normal : ∀ x ∈ coord mt, ∀ y : Fin r → V, (0, fun i => br (y i) (x.2 i)) ∈ coord mt)
    (tate : ∀ p, Nat.Prime p → ∃ x ∈ coord (mono p), x.1 ≠ 0)
    (proj : ∀ p, Nat.Prime p → ∀ i v, ∃ x ∈ coord (mono p), x.2 i = v)
    (separate : ∀ p, Nat.Prime p → ∀ i j, i ≠ j →
      ∃ x ∈ coord (mono p), x.2 i ≠ 0 ∧ x.2 j = 0)
    (closed : ∀ p, Nat.Prime p → ∀ x ∈ coord (mono p), ∀ y ∈ coord (mono p),
      (0, fun i => br (y.2 i) (x.2 i)) ∈ coord (mono p))
    (orbit : (Module.finrank K (coord (mono 2)) : Cardinal) ≤ Algebra.trdeg K E) :
    (∀ p, Nat.Prime p → (p ∈ S → mono p = mt) ∧ Module.finrank K (coord (mono p)) = 1 + n * r) ∧
    coord mt = ⊤ ∧ Module.finrank K (coord mt) = 1 + n * r ∧
    ((1 + n * r : ℕ) : Cardinal) ≤ Algebra.trdeg K E ∧
    (∀ D : ℕ, Algebra.trdeg K E ≤ D → D ≤ Module.finrank K (K × (Fin r → V)) →
      Algebra.trdeg K E = ↑D ∧ D = 1 + n * r ∧
      (n = 10 → r = 1 → Algebra.trdeg K E = 11) ∧
      (n = 3 → r = 2 → Algebra.trdeg K E = 7)) := by
  have dim : Module.finrank K V = n := by
    rcases shape with ⟨rfl, e, he, _, heq⟩ | ⟨rfl, e, he, _, heq⟩
    · have hrange : LinearMap.range e = sp4LieSubmodule K := Submodule.ext heq
      rw [← LinearMap.finrank_range_of_inj he, hrange]
      exact (sp4_finrank K (by norm_num)).1
    · have hrange : LinearMap.range e = sl2LieSubmodule K := Submodule.ext heq
      rw [← LinearMap.finrank_range_of_inj he, hrange]
      exact sl2_finrank_eq K
  have ambient : Module.finrank K (K × (Fin r → V)) = 1 + n * r := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype]
    simp [dim, Nat.mul_comm]
  obtain ⟨x, hx, nx, nontriv⟩ := hodge
  have mtFull : coord mt = ⊤ := by
    apply assemble (coord mt) ⟨x, hx, nx⟩
    intro i T hi
    apply fill_projection br simple
    · intro z hz w
      exact ⟨fun _ => w, rfl, normal z hz _⟩
    · obtain ⟨w, hw⟩ := centerless _ (nontriv i)
      let y : Fin r → V := Pi.single i w
      refine ⟨br w (x.2 i), ⟨_, normal x hx y, by simp [y], ?_⟩, hw⟩
      intro j hj
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [y, Pi.single_eq_of_ne hji]
  have monoFull : ∀ p, Nat.Prime p → coord (mono p) = ⊤ := by
    intro p hp
    apply assemble _ (tate p hp)
    intro i T hi
    exact simultaneousProjection br centerless simple _ (proj p hp) (separate p hp)
      (closed p hp) i _ (nontriv ⟨0, hr⟩) T hi
  have dims : ∀ p, Nat.Prime p → Module.finrank K (coord (mono p)) = 1 + n * r := by
    intro p hp
    rw [monoFull p hp, finrank_top, ambient]
  rw [dims 2 Nat.prime_two] at orbit
  refine ⟨fun p hp => ⟨fun hS => faithful (hmono p hp hS) hmt
    ((monoFull p hp).trans mtFull.symm), dims p hp⟩, mtFull, ?_, orbit, ?_⟩
  · rw [mtFull, finrank_top, ambient]
  · intro D upper bound
    rw [ambient] at bound
    have hD : D = 1 + n * r := le_antisymm bound (Nat.cast_le.mp (orbit.trans upper))
    have hE := le_antisymm upper (hD.symm ▸ orbit : (D : Cardinal) ≤ Algebra.trdeg K E)
    refine ⟨hE, hD, ?_, ?_⟩
    · intro hn h1
      rw [hE, hD, hn, h1]
      norm_num
    · intro hn h2
      rw [hE, hD, hn, h2]
      norm_num

end SiegelHilbert118
end
end
