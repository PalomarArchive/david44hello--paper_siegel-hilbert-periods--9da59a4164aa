/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Siegel and Hilbert–Asai periods
Four conditional results from Theorems 1–5. The connected subgroup, period comparison,
volume bounds and generic fiber hypotheses are explicit. The automorphic realizations,
the geometric orbit and weight theorems, and identification of actual motivic groups
are outside this comparison. The remaining library lemmas support these deductions.
-/

@[expose] public section
noncomputable section
namespace SiegelHilbert118
open Matrix Finset

def symplecticJ (R : Type*) [Ring R] : Matrix (Fin 4) (Fin 4) R :=
  !![ 0,  0, 1, 0;
      0,  0, 0, 1;
     -1,  0, 0, 0;
      0, -1, 0, 0]

def IsGSp4 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) (μ : R) : Prop :=
  M.transpose * symplecticJ R * M = μ • symplecticJ R

-- Preserve the library's first Fin 4 numeral so Lean shares the same proof
-- of the nonzero modulus in the matrix indices below.
def doubleTransposition : Equiv.Perm (Fin 4) :=
  Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3

def peterssonQuadric {R : Type*} [CommRing R] (P : Matrix (Fin 4) (Fin 4) R) : R :=
  P 0 0 * P 2 0 + P 1 0 * P 3 0

def blockA {R : Type*} (P : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 2) (Fin 2) R :=
  !![P 0 0, P 0 1; P 1 0, P 1 1]

def blockC {R : Type*} (P : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 2) (Fin 2) R :=
  !![P 2 0, P 2 1; P 3 0, P 3 1]

def IsCriticalStdPos (κ : ℕ) (m : ℤ) : Prop :=
  Even m ∧ 2 ≤ m ∧ m ≤ (κ : ℤ) - 2

def wanDegreeStd (κ m : ℕ) : ℕ := 2 * κ - 2 + 3 * m

def AlgProportional {C : Type*} [Field C] (k : Subfield C) (u v : C) : Prop :=
  u ≠ 0 ∧ v ≠ 0 ∧ u / v ∈ k

-- The source definitions precede the field instance. Use their ring instances
-- here, then restore the field instance for the four statements.
section
attribute [-instance] ZMod.instField

def IsF2AffineBasis {d : ℕ} (ε : Fin (d + 1) → (Fin d → ZMod 2)) : Prop :=
  LinearIndependent (ZMod 2) (fun j : Fin d => ε j.succ - ε 0)

structure SiegelStdLInput (C : Type*) [Field C] (k : Subfield C) where
  κ : ℕ
  hκ_ge : 4 ≤ κ
  hκ_even : Even κ
  t : C
  ht_ne : t ≠ 0
  P : Matrix (Fin 4) (Fin 4) C
  hP_symp : IsGSp4 P (t ^ (2 * κ - 3))
  hP_symp_right : P * symplecticJ C * P.transpose = (t ^ (2 * κ - 3)) • symplecticJ C
  I_norm : C
  N_norm : C
  cPlusV : C
  cMinusV : C
  cPlusW : C
  cMinusW : C
  L_std : ℤ → C
  L_std_tw : ℕ → C
  hq_I : AlgProportional k (peterssonQuadric P) (t ^ (2 * (2 * κ - 3)) * I_norm)
  hI_N : AlgProportional k I_norm (t ^ 3 * N_norm)
  hcPlusV : AlgProportional k cPlusV ((t ^ (2 * (2 * κ - 3)))⁻¹ * (blockC P).det)
  hcMinusV : AlgProportional k cMinusV ((t ^ (2 * (2 * κ - 3)))⁻¹ * (blockA P).det)
  hcPlusW :
    AlgProportional k cPlusW
      ((t ^ (2 * (2 * κ - 3)))⁻¹ *
        ((P 0 0 * P 1 1 - P 1 0 * P 0 1) * (P 2 0 * P 3 3 - P 3 0 * P 2 3) -
         (P 0 0 * P 1 3 - P 1 0 * P 0 3) * (P 2 0 * P 3 1 - P 3 0 * P 2 1)))
  hcMinusW : AlgProportional k cMinusW cPlusW
  h_hpss : ∀ m : ℕ, IsCriticalStdPos κ (m : ℤ) →
    AlgProportional k (L_std (m : ℤ)) (t ^ (2 * κ + 3 * m) * N_norm)
  h_hpss_tw : ∀ m : ℕ, IsCriticalStdPos κ (m : ℤ) →
    AlgProportional k (L_std_tw m) (t ^ (2 * κ + 3 * m) * N_norm)
  h_bocherer : ∀ m : ℕ, IsCriticalStdPos κ (m : ℤ) →
    AlgProportional k (L_std (1 - (m : ℤ))) (t ^ ((2 : ℤ) - 5 * (m : ℤ)) * L_std (m : ℤ))

structure WanBoundsModel (C : Type*) [Field C] (k : Subfield C) (t q : C) (w : ℕ) where
  ht_ne : t ≠ 0
  hq_ne : q ≠ 0
  isEffective : C → Prop
  isExtended : C → Prop
  wanDeg : C → WithTop ℕ
  eff_iff_lt_top : ∀ z : C, isEffective z ↔ wanDeg z < ⊤
  eff_of_prop : ∀ {u v : C}, AlgProportional k u v → (isEffective u ↔ isEffective v)
  ext_of_prop : ∀ {u v : C}, AlgProportional k u v → (isExtended u ↔ isExtended v)
  deg_of_prop : ∀ {u v : C}, AlgProportional k u v → wanDeg u = wanDeg v
  monomial_ext : ∀ b : ℤ, isExtended (t ^ b * q)
  upper_realization : ∀ b : ℕ,
    wanDeg (t ^ (b : ℤ) * q) ≤ ((1 + b + 2 * w : ℕ) : WithTop ℕ)
  lower_translation : ∀ (b : ℤ) (m : ℕ),
    wanDeg (t ^ b * q) ≤ (m : WithTop ℕ) → 0 ≤ b ∧ b + (2 * w : ℤ) ≤ (m : ℤ) - 1

structure SignedShimuraInput (d : ℕ) (C : Type*) [Field C] (k : Subfield C) where
  hd : 2 ≤ d
  κ : ℕ
  hκ_ge : 4 ≤ κ
  hκ_even : Even κ
  t : C
  ht_ne : t ≠ 0
  alpha : (Fin d → ZMod 2) → C
  h_alpha_ne : ∀ η, alpha η ≠ 0
  shimuraU : (Fin d → ZMod 2) → C
  delta : Fin d → ZMod 2
  h_bsw_bridge : ∀ ε : Fin d → ZMod 2,
    AlgProportional k (alpha (delta + ε)) (t ^ (d * (κ - 1)) * shimuraU ε)
  L_hilb : (Fin d → ZMod 2) → ℕ → C
  h_top_ne_zero : ∀ ε : Fin d → ZMod 2, L_hilb ε (κ - 1) ≠ 0
  h_shimura_L : ∀ (ε : Fin d → ZMod 2) (m : ℕ),
    1 ≤ m → m ≤ κ - 1 → L_hilb ε m ≠ 0 →
    AlgProportional k (L_hilb ε m) (t ^ (d * m) * shimuraU ε)
  isEffective : C → Prop
  wanDeg : C → WithTop ℕ
  eff_iff_lt_top : ∀ z : C, isEffective z ↔ wanDeg z < ⊤
  eff_of_prop : ∀ {u v : C}, AlgProportional k u v → (isEffective u ↔ isEffective v)
  deg_of_prop : ∀ {u v : C}, AlgProportional k u v → wanDeg u = wanDeg v
  alpha_upper : ∀ η : Fin d → ZMod 2,
    wanDeg (alpha η) ≤ ((1 + d * (κ - 1) : ℕ) : WithTop ℕ)
  alpha_lower : ∀ (η : Fin d → ZMod 2) (b : ℤ) (m : ℕ),
    wanDeg (t ^ b * alpha η) ≤ (m : WithTop ℕ) →
    0 ≤ b ∧ b + ((d * (κ - 1) : ℕ) : ℤ) ≤ (m : ℤ) - 1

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
  sorry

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
  sorry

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
  sorry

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
  sorry

end SiegelHilbert118
end
end
