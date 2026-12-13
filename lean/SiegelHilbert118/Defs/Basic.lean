/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Subfield.Basic

/-! # Core Definitions for *Siegel $\mathrm{GSp}_4$ and Hilbert Automorphic Motives*

Pure Mathlib definitions (trust surface) covering:
1. Symplectic and orthogonal matrix groups and Lie algebras (`GSp_4`, `Sp_4`, `sp_4`, `gsp_4`,
   `sl_2`, `SO_4`, `so_4`, Kronecker `Spin_4 -> SO_4`, and `Sym^3 ⊗ det⁻¹ : GL_2 -> GSp_4`);
2. Siegel and Hilbert cohomological weights, Hodge--Tate indices, and critical standard $L$-value ranges;
3. Permutation centralizer `C_{S_4}((12)(34))` and 2-block partitions;
4. Petersson quadric `q = aᵀ c`, Darboux diagonal specialization, and exact Wan volume degrees;
5. `𝔽₂`-affine bases of signatures, integer exponent matrices, pure tensors, Segre `2 × 2` flattening
   minors, and partial complex conjugations;
6. Simple Lie types and adjoint Sen-weight bounds for higher-rank disjointness. -/

@[expose] public section
noncomputable section

namespace SiegelHilbert118

open Matrix Finset

/-! ### 1. Symplectic and Orthogonal Linear Algebra -/

/-- Standard $4 \times 4$ symplectic form $J = \begin{pmatrix} 0 & I_2 \\ -I_2 & 0 \end{pmatrix}$
(Paper §1.2, §4.1). -/
def symplecticJ (R : Type*) [Ring R] : Matrix (Fin 4) (Fin 4) R :=
  !![ 0,  0, 1, 0;
      0,  0, 0, 1;
     -1,  0, 0, 0;
      0, -1, 0, 0]

/-- Betti infinite Frobenius $F_\infty = \operatorname{diag}(1, 1, -1, -1)$ in a Darboux eigenbasis
(Paper §1.2, §4.1). -/
def bettiFInf (R : Type*) [Ring R] : Matrix (Fin 4) (Fin 4) R :=
  !![1, 0,  0,  0;
     0, 1,  0,  0;
     0, 0, -1,  0;
     0, 0,  0, -1]

/-- Symplectic similitude condition $M^\top J M = \mu J$. -/
def IsGSp4 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) (μ : R) : Prop :=
  M.transpose * symplecticJ R * M = μ • symplecticJ R

/-- Symplectic group condition $M^\top J M = J$. -/
def IsSp4 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) : Prop :=
  M.transpose * symplecticJ R * M = symplecticJ R

/-- The symplectic Lie algebra $\mathfrak{sp}_4(K) = \{X \in M_4(K) : X^\top J + J X = 0\}$. -/
def sp4LieSubmodule (K : Type*) [Field K] : Submodule K (Matrix (Fin 4) (Fin 4) K) where
  carrier := {X | X.transpose * symplecticJ K + symplecticJ K * X = 0}
  add_mem' {X Y} hX hY := by
    change (X + Y).transpose * symplecticJ K + symplecticJ K * (X + Y) = 0
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
    calc
      X.transpose * symplecticJ K + Y.transpose * symplecticJ K +
          (symplecticJ K * X + symplecticJ K * Y)
        = (X.transpose * symplecticJ K + symplecticJ K * X) +
          (Y.transpose * symplecticJ K + symplecticJ K * Y) := by abel
      _ = 0 + 0 := by rw [hX, hY]
      _ = 0 := zero_add 0
  zero_mem' := by
    change (0 : Matrix (Fin 4) (Fin 4) K).transpose * symplecticJ K +
      symplecticJ K * 0 = 0
    simp
  smul_mem' c {X} hX := by
    change (c • X).transpose * symplecticJ K + symplecticJ K * (c • X) = 0
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hX, smul_zero]

/-- The symplectic similitude Lie algebra
$\mathfrak{gsp}_4(K) = \{X \in M_4(K) : \exists c \in K,\; X^\top J + J X = c J\}$. -/
def gsp4LieSubmodule (K : Type*) [Field K] : Submodule K (Matrix (Fin 4) (Fin 4) K) where
  carrier := {X | ∃ c : K, X.transpose * symplecticJ K + symplecticJ K * X = c • symplecticJ K}
  add_mem' {X Y} := by
    rintro ⟨c₁, hX⟩ ⟨c₂, hY⟩
    refine ⟨c₁ + c₂, ?_⟩
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, add_smul]
    calc
      X.transpose * symplecticJ K + Y.transpose * symplecticJ K +
          (symplecticJ K * X + symplecticJ K * Y)
        = (X.transpose * symplecticJ K + symplecticJ K * X) +
          (Y.transpose * symplecticJ K + symplecticJ K * Y) := by abel
      _ = c₁ • symplecticJ K + c₂ • symplecticJ K := by rw [hX, hY]
  zero_mem' := ⟨0, by simp⟩
  smul_mem' a {X} := by
    rintro ⟨c, hX⟩
    refine ⟨a * c, ?_⟩
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hX, smul_smul]

/-- The special linear Lie algebra $\mathfrak{sl}_2(K) = \{X \in M_2(K) : \operatorname{tr}(X) = 0\}$. -/
def sl2LieSubmodule (K : Type*) [Field K] : Submodule K (Matrix (Fin 2) (Fin 2) K) where
  carrier := {X | Matrix.trace X = 0}
  add_mem' {X Y} hX hY := by
    change Matrix.trace (X + Y) = 0
    rw [Matrix.trace_add, hX, hY, zero_add]
  zero_mem' := by
    change Matrix.trace (0 : Matrix (Fin 2) (Fin 2) K) = 0
    simp
  smul_mem' c {X} hX := by
    change Matrix.trace (c • X) = 0
    rw [Matrix.trace_smul, hX, smul_zero]

/-- Explicit $4 \times 4$ Kronecker product $A \otimes B$ on $R^2 \otimes R^2 \cong R^4$
in basis $(e_0 \otimes e_0, e_0 \otimes e_1, e_1 \otimes e_0, e_1 \otimes e_1)$. -/
def kronecker2x2 {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 4) (Fin 4) R :=
  !![A 0 0 * B 0 0, A 0 0 * B 0 1, A 0 1 * B 0 0, A 0 1 * B 0 1;
     A 0 0 * B 1 0, A 0 0 * B 1 1, A 0 1 * B 1 0, A 0 1 * B 1 1;
     A 1 0 * B 0 0, A 1 0 * B 0 1, A 1 1 * B 0 0, A 1 1 * B 0 1;
     A 1 0 * B 1 0, A 1 0 * B 1 1, A 1 1 * B 1 0, A 1 1 * B 1 1]

/-- The symmetric nondegenerate orthogonal form $\det_1 \otimes \det_2$ on $R^2 \otimes R^2 \cong R^4$
preserved by $\mathrm{SL}_2 \times \mathrm{SL}_2$ (Paper Prop. 3.1 Step 4 and Thm. 6.6(2)). -/
def so4FormS (R : Type*) [Ring R] : Matrix (Fin 4) (Fin 4) R :=
  !![0,  0,  0, 1;
     0,  0, -1, 0;
     0, -1,  0, 0;
     1,  0,  0, 0]

/-- The orthogonal Lie algebra $\mathfrak{so}_4(K, S) = \{X \in M_4(K) : X^\top S + S X = 0\}$. -/
def so4LieSubmodule (K : Type*) [Field K] : Submodule K (Matrix (Fin 4) (Fin 4) K) where
  carrier := {X | X.transpose * so4FormS K + so4FormS K * X = 0}
  add_mem' {X Y} hX hY := by
    change (X + Y).transpose * so4FormS K + so4FormS K * (X + Y) = 0
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
    calc
      X.transpose * so4FormS K + Y.transpose * so4FormS K +
          (so4FormS K * X + so4FormS K * Y)
        = (X.transpose * so4FormS K + so4FormS K * X) +
          (Y.transpose * so4FormS K + so4FormS K * Y) := by abel
      _ = 0 + 0 := by rw [hX, hY]
      _ = 0 := zero_add 0
  zero_mem' := by
    change (0 : Matrix (Fin 4) (Fin 4) K).transpose * so4FormS K + so4FormS K * 0 = 0
    simp
  smul_mem' c {X} hX := by
    change (c • X).transpose * so4FormS K + so4FormS K * (c • X) = 0
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hX, smul_zero]

/-- Explicit $4 \times 4$ matrix of $\operatorname{Sym}^3(A)$ in basis $(x^3, x^2 y, x y^2, y^3)$
for $A = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$ (Paper Prop. 3.1 Step 4). -/
def sym3Matrix {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 4) (Fin 4) R :=
  let a := A 0 0; let b := A 0 1; let c := A 1 0; let d := A 1 1
  !![    a ^ 3,         a ^ 2 * b,             a * b ^ 2,         b ^ 3;
     3 * a ^ 2 * c, a ^ 2 * d + 2 * a * b * c, 2 * a * b * d + b ^ 2 * c, 3 * b ^ 2 * d;
     3 * a * c ^ 2, 2 * a * c * d + b * c ^ 2, a * d ^ 2 + 2 * b * c * d, 3 * b * d ^ 2;
         c ^ 3,         c ^ 2 * d,             c * d ^ 2,         d ^ 3]

/-- The invariant alternating symplectic form on $\operatorname{Sym}^3(K^2)$ in basis
$(x^3, x^2 y, x y^2, y^3)$. -/
def sym3J (R : Type*) [Ring R] : Matrix (Fin 4) (Fin 4) R :=
  !![ 0,  0,  0, 3;
      0,  0, -1, 0;
      0,  1,  0, 0;
     -3,  0,  0, 0]

/-- The algebraic group morphism $\Phi(A) := (\det A)^{-1} \operatorname{Sym}^3(A)$ on
$\mathrm{GL}_2(K)$ (Paper Prop. 3.1 Step 4). -/
def sym3Phi {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 4) (Fin 4) K :=
  (A.det)⁻¹ • sym3Matrix A

/-! ### 2. Permutation Group $C_{S_4}((12)(34))$ (Prop. 3.1 Step 3) -/

/-- The fixed-point-free involution $\iota = (0\ 1)(2\ 3) \in S_4$. -/
def doubleTransposition : Equiv.Perm (Fin 4) :=
  Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3

/-- The centralizer subgroup $C_{S_4}((0\ 1)(2\ 3)) \le S_4$. -/
def centralizerDoubleTransp : Subgroup (Equiv.Perm (Fin 4)) :=
  Subgroup.centralizer ({doubleTransposition} : Set (Equiv.Perm (Fin 4)))

/-- The $2$-block partition $\{\{0, 1\}, \{2, 3\}\}$ preserved by $C_{S_4}((0\ 1)(2\ 3))$. -/
def block01 : Finset (Fin 4) := {0, 1}
def block23 : Finset (Fin 4) := {2, 3}

/-- A permutation preserves the 2-block partition $\{\{0, 1\}, \{2, 3\}\}$. -/
def PreservesTwoBlockPartition (σ : Equiv.Perm (Fin 4)) : Prop :=
  (block01.image σ = block01 ∧ block23.image σ = block23) ∨
  (block01.image σ = block23 ∧ block23.image σ = block01)

/-! ### 3. Siegel Weights, Darboux Matrices, and Standard $L$-Value Critical Ranges -/

/-- Cohomological Siegel weight $(k_1, k_2)$ with $k_1 \ge k_2 \ge 3$ (Paper §1.2). -/
structure SiegelWeight where
  k₁ : ℕ
  k₂ : ℕ
  hk₂ : 3 ≤ k₂
  hk₁ : k₂ ≤ k₁

/-- Motivic weight $w = k_1 + k_2 - 3$ of a genus-$2$ Siegel spin motive. -/
def SiegelWeight.w (wt : SiegelWeight) : ℕ := wt.k₁ + wt.k₂ - 3

/-- The four Hodge--Tate indices $\{0, k_2 - 2, k_1 - 1, w\}$ of $\rho_{\pi,\lambda}$. -/
def SiegelWeight.htIndices (wt : SiegelWeight) : Fin 4 → ℕ :=
  ![0, wt.k₂ - 2, wt.k₁ - 1, wt.w]

/-- Kurokawa's full-level eigenform $\Upsilon_{20} \in S_{20}(\mathrm{Sp}_4(\mathbb{Z}))$
has scalar weight $(20, 20)$ and motivic weight $w = 37$. -/
def kurokawa20Weight : SiegelWeight :=
  ⟨20, 20, by omega, by omega⟩

/-- The Petersson quadric $q = a^\top c = A_{11} C_{11} + A_{21} C_{21}$ of a $4 \times 4$
inverse comparison matrix $P = \begin{pmatrix} A & B \\ C & D \end{pmatrix}$ (Paper §1.2, §4.1). -/
def peterssonQuadric {R : Type*} [CommRing R] (P : Matrix (Fin 4) (Fin 4) R) : R :=
  P 0 0 * P 2 0 + P 1 0 * P 3 0

/-- Top-left $2 \times 2$ block $A$ of $P \in M_4(R)$. -/
def blockA {R : Type*} (P : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 2) (Fin 2) R :=
  !![P 0 0, P 0 1; P 1 0, P 1 1]

/-- Bottom-left $2 \times 2$ block $C$ of $P \in M_4(R)$. -/
def blockC {R : Type*} (P : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 2) (Fin 2) R :=
  !![P 2 0, P 2 1; P 3 0, P 3 1]

/-- Darboux diagonal specialization matrix
$P(s; x, y, z, h) = \begin{pmatrix} \operatorname{diag}(x, y) & 0 \\ \operatorname{diag}(z, h) & s^w \operatorname{diag}(x^{-1}, y^{-1}) \end{pmatrix}$
(Paper Thm. 4.3). -/
def darbouxSpecMatrix {K : Type*} [Field K] (s x y z h : K) (w : ℕ) :
    Matrix (Fin 4) (Fin 4) K :=
  !![x, 0,         0,         0;
     0, y,         0,         0;
     z, 0, s ^ w * x⁻¹,       0;
     0, h,         0, s ^ w * y⁻¹]

/-- Regularity condition for Böcherer's archimedean factor
$G(s) = \Gamma_{\mathbb{R}}(s)\Gamma_{\mathbb{C}}(s+\kappa-1)\Gamma_{\mathbb{C}}(s+\kappa-2)$
at an integer $s \in \mathbb{Z}$ (Paper Thm. 4.3). -/
def stdGammaRegular (κ : ℕ) (s : ℤ) : Prop :=
  3 - (κ : ℤ) ≤ s ∧ (0 < s ∨ Odd s)

/-- Positive critical range for $L_{\mathrm{std}}(F, s)$: even $m$ with $2 \le m \le \kappa - 2$. -/
def IsCriticalStdPos (κ : ℕ) (m : ℤ) : Prop :=
  Even m ∧ 2 ≤ m ∧ m ≤ (κ : ℤ) - 2

/-- Negative critical range for $L_{\mathrm{std}}(F, s)$: odd $j$ with $3 - \kappa \le j \le -1$. -/
def IsCriticalStdNeg (κ : ℕ) (j : ℤ) : Prop :=
  Odd j ∧ 3 - (κ : ℤ) ≤ j ∧ j ≤ -1

/-- Exact critical integer set for $L_{\mathrm{std}}(F, s)$. -/
def IsCriticalStd (κ : ℕ) (s : ℤ) : Prop :=
  IsCriticalStdPos κ s ∨ IsCriticalStdNeg κ s

/-- Exact Wan semialgebraic volume degree $1 + w + 3m = 2\kappa - 2 + 3m$ for effective
positive critical values $L_{\mathrm{std}}(F, m)$ (Paper Thm. 3(2), Cor. 5.4). -/
def wanDegreeStd (κ m : ℕ) : ℕ := 2 * κ - 2 + 3 * m

/-- Weighted degree of a monomial $t^b \prod_i z_i^{e_i}$ with cost $1$ for $t$ and
costs `cost i` for `z_i` (Paper §5.2). -/
def weightedMonomialCost {ι : Type*} [Fintype ι] (cost : ι → ℕ) (b : ℕ) (e : ι → ℕ) : ℕ :=
  b + ∑ i : ι, e i * cost i

/-- Algebraic proportionality $u \sim v$ over an ambient subfield $K \subset \mathbb{C}$
(represented abstractly as `u / v` lying in a specified multiplicative subgroup / field `kStar`). -/
def AlgProportional {C : Type*} [Field C] (k : Subfield C) (u v : C) : Prop :=
  u ≠ 0 ∧ v ≠ 0 ∧ u / v ∈ k

/-! ### 4. Hilbert Weights, $\mathbb{F}_2$-Affine Bases, and Segre Flattening (§6) -/

/-- Cohomological Hilbert weight $\mathbf{k} = (k_\tau)_{\tau \in \Sigma_F}$ over a totally real
field of degree $d \ge 2$: $k_\tau \ge 2$ of uniform parity (Paper §6). -/
structure HilbertWeight (d : ℕ) where
  hd : 2 ≤ d
  k : Fin d → ℕ
  hk_ge : ∀ τ, 2 ≤ k τ
  hk_par : ∀ τ₁ τ₂, k τ₁ % 2 = k τ₂ % 2

/-- Maximum weight $k_0 = \max_\tau k_\tau$. -/
def HilbertWeight.k₀ {d : ℕ} (wt : HilbertWeight d) : ℕ :=
  Finset.univ.sup wt.k

/-- Motivic weight $w = k_0 - 1$. -/
def HilbertWeight.w {d : ℕ} (wt : HilbertWeight d) : ℕ :=
  wt.k₀ - 1

/-- Asai motivic weight $W_{\mathrm{As}} = \sum_\tau (k_\tau - 1)$. -/
def HilbertWeight.W_As {d : ℕ} (wt : HilbertWeight d) : ℕ :=
  ∑ τ : Fin d, (wt.k τ - 1)

/-- Lower labeled Hodge--Tate index $(k_0 - k_\tau)/2$. -/
def HilbertWeight.htLow {d : ℕ} (wt : HilbertWeight d) (τ : Fin d) : ℕ :=
  (wt.k₀ - wt.k τ) / 2

/-- Upper labeled Hodge--Tate index $(k_0 + k_\tau - 2)/2$. -/
def HilbertWeight.htHigh {d : ℕ} (wt : HilbertWeight d) (τ : Fin d) : ℕ :=
  (wt.k₀ + wt.k τ - 2) / 2

/-- Subset-sum Hodge--Tate index $\sum_{\tau \in S} (k_\tau - 1)$ on an Asai block. -/
def HilbertWeight.asaiSubsetHT {d : ℕ} (wt : HilbertWeight d) (S : Finset (Fin d)) : ℕ :=
  ∑ τ ∈ S, (wt.k τ - 1)

/-- An $\mathbb{F}_2$-affine basis $\{\varepsilon_0, \dots, \varepsilon_d\}$ of $\mathbb{F}_2^d$:
the differences $\{\varepsilon_j - \varepsilon_0\}_{j=1}^d$ are linearly independent over $\mathbb{F}_2$
(Paper Thm. 6.7(3)). -/
def IsF2AffineBasis {d : ℕ} (ε : Fin (d + 1) → (Fin d → ZMod 2)) : Prop :=
  LinearIndependent (ZMod 2) (fun j : Fin d => ε j.succ - ε 0)

/-- The $(d+1) \times (d+1)$ integer exponent matrix with rows $(1, (\mathbf{1}_{\varepsilon_j(\tau) = 1})_\tau)$
(Paper Thm. 6.7(3)). -/
def affineExponentMatrix {d : ℕ} (ε : Fin (d + 1) → (Fin d → ZMod 2)) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
  fun j c =>
    Fin.cases (1 : ℤ) (fun τ => (ZMod.val (ε j τ) : ℤ)) c

/-- Pure tensor predicate on $V = (\mathrm{Fin}\ d \to \mathrm{Bool}) \to K$
(Paper Thm. 6.8). -/
def IsPureTensor {d : ℕ} {K : Type*} [CommRing K] (v : (Fin d → Bool) → K) : Prop :=
  ∃ (s : K) (c : Fin d → Bool → K), ∀ η : Fin d → Bool, v η = s * ∏ τ : Fin d, c τ (η τ)

/-- Partial complex conjugation $F_\tau$ acting as $\operatorname{diag}(1, -1)$ on the $\tau$-th
coordinate of $(\mathrm{Fin}\ d \to \mathrm{Bool}) \to K$ (Paper Thm. 6.8). -/
def partialConj {d : ℕ} {K : Type*} [CommRing K] (τ : Fin d)
    (v : (Fin d → Bool) → K) : (Fin d → Bool) → K :=
  fun η => if η τ then v η else -v η

/-- $2 \times 2$ tensor-flattening minor cutting out the Segre variety $S_{\mathrm{signed}}$
across any bipartition $S \sqcup S^c$ of $\mathrm{Fin}\ d$ (Paper Thm. 6.8). -/
def flatteningMinor {d : ℕ} {K : Type*} [CommRing K]
    (v : (Fin d → Bool) → K) (S : Finset (Fin d))
    (η₁ η₂ ξ₁ ξ₂ : Fin d → Bool) : K :=
  let merge (a b : Fin d → Bool) (i : Fin d) : Bool := if i ∈ S then a i else b i
  v (merge η₁ ξ₁) * v (merge η₂ ξ₂) - v (merge η₁ ξ₂) * v (merge η₂ ξ₁)

/-! ### 5. Simple Lie Types and Adjoint Sen-Weight Separation (§7) -/

/-- Classification tag for simple Lie factors entering Lemma 7.1 / Theorem 7.2. -/
inductive SimpleLieType where
  | sp4
  | sl2
  | other (dim : ℕ) (hne_sp4 : dim ≠ 10) (hne_sl2 : dim ≠ 3)
  deriving DecidableEq

/-- Lie algebra dimension of a simple factor type ($\dim \mathfrak{sp}_4 = 10$,
$\dim \mathfrak{sl}_2 = 3$). -/
def SimpleLieType.dim : SimpleLieType → ℕ
  | .sp4 => 10
  | .sl2 => 3
  | .other d _ _ => d

/-- Adjoint Sen-weight profile of a simple Levi factor: Lie type plus maximum adjoint
$\mu_{\mathrm{HT}}$-weight (Paper Lemma 7.1(2a), Thm. 7.2). -/
structure SimpleFactorProfile where
  lieType : SimpleLieType
  maxAdjWeight : ℕ

/-- Two simple factor profiles are separated by Lemma 7.1(2a) if they differ either in
Lie type (e.g. $\mathfrak{sp}_4 \not\cong \mathfrak{sl}_2$) or in maximum adjoint
$\mu_{\mathrm{HT}}$-weight. -/
def AdjointWeightSeparated (p q : SimpleFactorProfile) : Prop :=
  p.lieType.dim ≠ q.lieType.dim ∨ p.maxAdjWeight ≠ q.maxAdjWeight

end SiegelHilbert118
end
end
