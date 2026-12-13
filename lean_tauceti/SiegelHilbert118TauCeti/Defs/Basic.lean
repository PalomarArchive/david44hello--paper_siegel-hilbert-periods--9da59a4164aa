/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Basic
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialOrthogonal.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Reductive
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Product
public import TauCeti.RepresentationTheory.ClassicalGroups.Symplectic
public import TauCeti.RepresentationTheory.InvariantForm
public import TauCeti.RepresentationTheory.CharacterTwist
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Data.ZMod.Basic

/-! # Core Definitions for the TauCeti Companion to *Siegel $\mathrm{GSp}_4$ and Hilbert Automorphic Motives*

Definitions built directly on `TauCeti` (`v4.35.0+patch1`) and Mathlib (`v4.35.0`):
1. Multi-form finite-type Hopf-algebra products $\mathrm{Sp}_4^R$, $\mathbb{G}_m \times \mathrm{Sp}_4^R$,
   $\mathrm{SL}_2^R$, $\mathbb{G}_m \times \mathrm{SL}_2^R$, $\mathrm{SO}_4^R$, and
   $\mathbb{G}_m \times \mathrm{SO}_4^R$;
2. Actual Kronecker representation `sl2ProdRep` of $\mathrm{SL}_2(K) \times \mathrm{SL}_2(K)$ on $K^4$
   and its symmetric orthogonal form `so4BilinForm`;
3. Actual $5$-dimensional primitive exterior square `primitiveExt2 K` inside $\bigwedge^2(K^4) \cong K^6$
   with its explicit $\mathrm{Sp}_4(K)$-action;
4. Real semialgebraic volume predicate `HasRealSemialgebraicVolume` using `TauCeti.IsSemialgebraic`
   and Lebesgue measure `MeasureTheory.volume`;
5. Matrix-coefficient right-translation maps, multi-variable weighted polynomial degrees, and
   Yoshida signed period products. -/

@[expose] public section
noncomputable section

namespace SiegelHilbert118TauCeti

open Matrix Finset

universe u

/-! ### 1. Multi-Form Algebraic Group Scheme Products (`TauCeti`) -/

/-- Recursive finite-type coordinate Hopf algebra of $\mathrm{Sp}_4^R \times \mathbb{G}_m$
(base case $R = 0$ is $\mathrm{GL}_1 = \mathbb{G}_m$). -/
def sp4PowerHopf (k : Type u) [Field k] : ℕ → TauCeti.FiniteTypeCommHopfAlgCat.{u, u} k
  | 0 => TauCeti.GeneralLinear.finiteTypeCoordinateHopfAlgebra k 1
  | n + 1 =>
      TauCeti.FiniteTypeCommHopfAlgCat.tensorProduct
        (TauCeti.Symplectic.finiteTypeCoordinateHopfAlgebra k 2)
        (sp4PowerHopf k n)

/-- Coordinate Hopf algebra of $\mathrm{SL}_2^R \times \mathbb{G}_m$. -/
def sl2PowerHopf (k : Type u) [Field k] : ℕ → TauCeti.FiniteTypeCommHopfAlgCat.{u, u} k
  | 0 => TauCeti.GeneralLinear.finiteTypeCoordinateHopfAlgebra k 1
  | n + 1 =>
      TauCeti.FiniteTypeCommHopfAlgCat.tensorProduct
        (TauCeti.SpecialLinear.finiteTypeCoordinateHopfAlgebra k 2)
        (sl2PowerHopf k n)

/-- Coordinate Hopf algebra of $\mathrm{SO}_4^R \times \mathbb{G}_m$. -/
def so4PowerHopf (k : Type u) [Field k] : ℕ → TauCeti.FiniteTypeCommHopfAlgCat.{u, u} k
  | 0 => TauCeti.GeneralLinear.finiteTypeCoordinateHopfAlgebra k 1
  | n + 1 =>
      TauCeti.FiniteTypeCommHopfAlgCat.tensorProduct
        (TauCeti.SpecialOrthogonal.finiteTypeCoordinateHopfAlgebra k 4)
        (so4PowerHopf k n)

/-! ### 2. Kronecker Representation of $\mathrm{SL}_2(K) \times \mathrm{SL}_2(K)$ and Orthogonal Form -/

/-- Explicit $4 \times 4$ Kronecker product $A \otimes B$ on $K^2 \otimes K^2 \cong K^4$. -/
def kron2 {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 4) (Fin 4) R :=
  !![A 0 0 * B 0 0, A 0 0 * B 0 1, A 0 1 * B 0 0, A 0 1 * B 0 1;
     A 0 0 * B 1 0, A 0 0 * B 1 1, A 0 1 * B 1 0, A 0 1 * B 1 1;
     A 1 0 * B 0 0, A 1 0 * B 0 1, A 1 1 * B 0 0, A 1 1 * B 0 1;
     A 1 0 * B 1 0, A 1 0 * B 1 1, A 1 1 * B 1 0, A 1 1 * B 1 1]

/-- Multiplicativity of `kron2` (needed to build `sl2ProdRep`). -/
lemma kron2_mul {R : Type*} [CommRing R] (A₁ A₂ B₁ B₂ : Matrix (Fin 2) (Fin 2) R) :
    kron2 (A₁ * A₂) (B₁ * B₂) = kron2 A₁ B₁ * kron2 A₂ B₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kron2, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring

lemma kron2_one {R : Type*} [CommRing R] :
    kron2 (1 : Matrix (Fin 2) (Fin 2) R) (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kron2]

/-- Actual Mathlib/TauCeti `Representation` of $\mathrm{SL}_2(K) \times \mathrm{SL}_2(K)$ on $K^4$
via the Kronecker product $\mathrm{Std}_2 \boxtimes \mathrm{Std}_2$. -/
def sl2ProdRep (K : Type*) [Field K] :
    Representation K
      (Matrix.SpecialLinearGroup (Fin 2) K × Matrix.SpecialLinearGroup (Fin 2) K)
      (Fin 4 → K) where
  toFun g := Matrix.toLin' (kron2 g.1.1 g.2.1)
  map_one' := by
    change Matrix.toLin' (kron2 (1 : Matrix (Fin 2) (Fin 2) K) 1) = LinearMap.id
    rw [kron2_one]; simp
  map_mul' g₁ g₂ := by
    change Matrix.toLin' (kron2 (g₁.1.1 * g₂.1.1) (g₁.2.1 * g₂.2.1)) =
      Matrix.toLin' (kron2 g₁.1.1 g₁.2.1) * Matrix.toLin' (kron2 g₂.1.1 g₂.2.1)
    rw [kron2_mul, Matrix.toLin'_mul]; rfl

/-- Symmetric nondegenerate orthogonal bilinear form $\det_1 \otimes \det_2$ on $K^4$. -/
def so4Matrix (R : Type*) [Ring R] : Matrix (Fin 4) (Fin 4) R :=
  !![0,  0,  0, 1;
     0,  0, -1, 0;
     0, -1,  0, 0;
     1,  0,  0, 0]

def so4BilinForm (K : Type*) [Field K] : LinearMap.BilinForm K (Fin 4 → K) :=
  Matrix.toBilin' (so4Matrix K)

/-! ### 3. Actual $5$-Dimensional Primitive Exterior Square $W = \bigwedge^2_0 V$ -/

/-- The six ordered index pairs `0 < 1 < 2 < 3` on `Fin 2 ⊕ Fin 2` labeling a basis of
$\bigwedge^2(K^4) \cong K^6$:
`0 ↦ (inl 0, inl 1)`, `1 ↦ (inl 0, inr 0)`, `2 ↦ (inl 0, inr 1)`,
`3 ↦ (inl 1, inr 0)`, `4 ↦ (inl 1, inr 1)`, `5 ↦ (inr 0, inr 1)`. -/
def ext2Pair : Fin 6 → (Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2)
  | 0 => (Sum.inl 0, Sum.inl 1)
  | 1 => (Sum.inl 0, Sum.inr 0)
  | 2 => (Sum.inl 0, Sum.inr 1)
  | 3 => (Sum.inl 1, Sum.inr 0)
  | 4 => (Sum.inl 1, Sum.inr 1)
  | 5 => (Sum.inr 0, Sum.inr 1)

/-- Induced $6 \times 6$ second exterior power matrix $\bigwedge^2 M$ of a $4 \times 4$ matrix
indexed by `Fin 2 ⊕ Fin 2`, with entry $(i, j)$ equal to the $2 \times 2$ minor
$M_{p_1, q_1} M_{p_2, q_2} - M_{p_1, q_2} M_{p_2, q_1}$. -/
def ext2Matrix {R : Type*} [CommRing R] (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) :
    Matrix (Fin 6) (Fin 6) R :=
  fun i j =>
    let p := ext2Pair i
    let q := ext2Pair j
    M p.1 q.1 * M p.2 q.2 - M p.1 q.2 * M p.2 q.1

/-- Symplectic contraction linear functional $\omega : \bigwedge^2(K^4) \to K$ sending each of
the two symplectic basis wedges $e_1^+ \wedge e_1^-$ (index `1`) and $e_2^+ \wedge e_2^-$
(index `4`) to $1$ (hence their sum to $2$) and all other basis wedges to $0$. -/
def symplecticContraction (K : Type*) [Field K] : (Fin 6 → K) →ₗ[K] K where
  toFun v := v 1 + v 4
  map_add' x y := by simp; ring
  map_smul' c x := by simp; ring

/-- The $5$-dimensional primitive exterior square $W = \bigwedge^2_0(K^4) := \ker(\omega)$. -/
def primitiveExt2 (K : Type*) [Field K] : Submodule K (Fin 6 → K) :=
  LinearMap.ker (symplecticContraction K)

/-! ### 4. Real Semialgebraic Volumes, Matrix Coefficients, Weighted Polynomials, and Yoshida Products -/

/-- Concrete real semialgebraic volume realization using `TauCeti.IsSemialgebraic` and
Lebesgue measure `MeasureTheory.volume` (Paper §1.2, §5.1). -/
def HasRealSemialgebraicVolume (m : ℕ) (x : ℝ) : Prop :=
  ∃ S : Set (Fin m → ℝ), TauCeti.IsSemialgebraic S ∧
    MeasureTheory.volume S = ENNReal.ofReal |x|

/-- Matrix coefficient $f_{\lambda, v}(g) = \lambda(\rho(g) v)$ on a group $G$ (Paper Lemma 5.2). -/
def matrixCoeff {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) (lam : Module.Dual K V) (v : V) : G → K :=
  fun g => lam (ρ g v)

/-- Right-regular representation of a group $G$ on functions $G \to K$:
$(R_h f)(g) = f(g h)$ (Paper Lemma 5.2). -/
def rightRegularRep (K G : Type*) [Field K] [Group G] : Representation K G (G → K) where
  toFun h :=
    { toFun := fun f g => f (g * h)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext f g; simp
  map_mul' h₁ h₂ := by ext f g; simp [mul_assoc]

/-- Weighted degree of a polynomial $f \in K[t, \mathcal{Z}]$ charging cost `1` to `t` (`none`)
and `cost i` to each coordinate `some i` (Paper §5.2, Thm. 5.3). -/
def weightedPolyDeg {ι : Type*} [Fintype ι] {K : Type*} [Field K]
    (cost : ι → ℕ) (f : MvPolynomial (Option ι) K) : ℕ :=
  f.support.sup (fun m => m none + ∑ i : ι, m (some i) * cost i)

/-- Yoshida signed period product $u(\varepsilon) = \prod_{\tau} c_\tau^{\varepsilon(\tau)}$
for $\varepsilon : \mathrm{Fin}\ d \to \mathbb{F}_2$ (Paper Thm. 6.7(3)). -/
def yoshidaProduct {d : ℕ} {C : Type*} [CommRing C]
    (cPlus cMinus : Fin d → C) (ε : Fin d → ZMod 2) : C :=
  ∏ τ : Fin d, if ε τ = 1 then cPlus τ else cMinus τ

/-- An $\mathbb{F}_2$-affine basis $\{\varepsilon_0, \dots, \varepsilon_d\}$ of $\mathbb{F}_2^d$. -/
def IsF2AffineBasis {d : ℕ} (ε : Fin (d + 1) → (Fin d → ZMod 2)) : Prop :=
  LinearIndependent (ZMod 2) (fun j : Fin d => ε j.succ - ε 0)

end SiegelHilbert118TauCeti
end
end
