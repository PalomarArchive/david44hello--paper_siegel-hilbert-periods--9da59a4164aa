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
# Signed Hilbert periods and critical values

One conditional theorem from Theorem 4(3) and Theorem 6.7. Signed comparison,
nonvanishing at the top index, critical ratios and volume hypotheses give
a sharp threshold. With a signed product factorization and an orbit bound
for the full family, every affine basis selects algebraically independent
periods and nonzero critical values together with the Tate parameter.
The paper supplies the geometric and automorphic inputs.
-/

@[expose] public section
noncomputable section
namespace SiegelHilbert118
open Matrix Finset

def AlgProportional {C : Type*} [Field C] (k : Subfield C) (u v : C) : Prop :=
  u ≠ 0 ∧ v ≠ 0 ∧ u / v ∈ k

-- The source definitions precede the field instance. Use their ring instances
-- here, then restore the field instance for the theorem.
section
attribute [-instance] ZMod.instField

def IsF2AffineBasis {d : ℕ} (ε : Fin (d + 1) → (Fin d → ZMod 2)) : Prop :=
  LinearIndependent (ZMod 2) (fun j : Fin d => ε j.succ - ε 0)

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

/-- Theorem 4(3) and Theorem 6.7. For d ≥ 2 and even κ ≥ 4, assume the signed
comparison with one sign shift, nonzero top values, critical ratios and volume
estimates. Nonzero lower critical values are ineffective and the top Wan degree
is 1 + d(κ − 1). With Yoshida factorization and a whole-family lower bound,
derive the signed field degree and independence with the Tate parameter for
each affine basis, allowing a different nonzero critical value at each sign. -/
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

end SiegelHilbert118
end
end
