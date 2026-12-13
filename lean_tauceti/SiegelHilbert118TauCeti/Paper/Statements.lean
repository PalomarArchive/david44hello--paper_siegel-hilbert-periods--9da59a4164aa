/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import SiegelHilbert118TauCeti.Defs.Basic
import SiegelHilbert118TauCeti.Proofs.TauCetiGroupHodge
import SiegelHilbert118TauCeti.Proofs.TauCetiRepTheory
import SiegelHilbert118TauCeti.Proofs.TauCetiSemialgWan
import SiegelHilbert118TauCeti.Proofs.TauCetiFieldTrdeg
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
public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.Reconstruction
public import TauCeti.Geometry.Hodge.Structure
public import TauCeti.Geometry.Hodge.Tate.Basic
public import TauCeti.Geometry.Hodge.Tate.Twist
public import TauCeti.Geometry.Hodge.Mixed.Basic
public import TauCeti.Geometry.Hodge.Mixed.Strictness
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-! # Phase-2 TauCeti Statements for *Siegel $\mathrm{GSp}_4$ and Hilbert Automorphic Motives*

Single-writer catalog of 16 scoped mathematical theorems built directly on `TauCeti`
(`v4.35.0+patch1`) and Mathlib (`v4.35.0`), deepening the pure-Mathlib Phase-1 baseline across:
- **Lane A (8 theorems):** Algebraic group schemes (`Sp_4` in char $0$, `SO_4`, `SL_2`, `PGL_2`,
  multi-form reductive products, smooth connected normal closed subgroups), pure weight-$0$ Hodge
  conjugation and Deligne's Mixed Hodge Structure strictness lift, uniqueness of invariant bilinear
  forms on `Sp_4` and `SL_2 × SL_2`, the $5$-dimensional primitive exterior square $W = \bigwedge^2_0 V$,
  and representation-theoretic character-twist descent and sign-character block-swap self-twist;
- **Lane B (8 theorems):** Real-coefficient semialgebraic volume properties (`TauCeti.IsSemialgebraic`
  over $\mathbb{R}$ + Lebesgue measure), matrix-coefficient right-translation representation theorem,
  field-level `AlgebraicIndependent` transfer under Tate shifts and scaling, actual fraction-field
  no-$h$-th-root theorem, weighted polynomial degree multiplicativity plus conditional Wan degree
  given split bounds, Yoshida $\mathbb{F}_2$-affine basis odd-determinant power relation plus
  conditional independence transfer given generator independence, Tannakian group-point
  reconstruction, and actual `IntermediateField` transcendence-basis tower law plus conditional
  dimension squeeze. -/

@[expose] public section
noncomputable section

namespace SiegelHilbert118TauCeti

open Matrix Finset CategoryTheory

universe u

/-! ### Lane A (Theorems 1--8): Algebraic Group Schemes, Hodge Structures, and Representation Theory -/

/-- **Theorem P2.1 (Siegel $\mathrm{Sp}_4$ Algebraic Group Scheme Properties; §§3.1--3.3, Thm. 1).**
Over any field $k$ of characteristic $0$ (`[CharZero k]` throughout):
1. $\mathrm{Sp}_4$ is geometrically connected, reductive, and linearly reductive;
2. For every $R \ge 0$, the multi-form group scheme $\mathrm{Sp}_4^R \times \mathbb{G}_m$ is reductive;
3. Every smooth geometrically connected normal closed subgroup of $\mathrm{Sp}_4^R \times \mathbb{G}_m$
   (represented contravariantly by a Hopf-algebra quotient by a normal Hopf ideal) is reductive. -/
theorem tauceti_sp4_group_scheme_properties (k : Type u) [Field k] [CharZero k] (R : ℕ) :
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
        (TauCeti.FiniteTypeCommHopfAlgCat.quotient (sp4PowerHopf k R) I)) :=
  tauceti_sp4_group_scheme_properties_proved k R

/-- **Theorem P2.2 (Hilbert/Asai $\mathrm{SO}_4$, $\mathrm{SL}_2$, and $\mathrm{PGL}_2$ Group Schemes; §6, Thm. 4).**
Over any field $k$ with $\operatorname{char} k \neq 2$:
1. $\mathrm{SO}_4$ is geometrically connected, semisimple, and reductive;
2. $\mathrm{SL}_2$ is geometrically connected and semisimple, and the conjugation map
   $\mathrm{SL}_2 \to \mathrm{PGL}_2$ is a central isogeny (`CommHopfAlgCat.IsCentralIsogeny`);
3. $\mathrm{PGL}_2$ is geometrically connected, semisimple, and reductive;
4. For every $R \ge 0$, both $\mathrm{SL}_2^R \times \mathbb{G}_m$ and $\mathrm{SO}_4^R \times \mathbb{G}_m$
   are reductive algebraic group schemes. -/
theorem tauceti_so4_sl2_pgl2_group_schemes (k : Type u) [Field k] [NeZero (2 : k)] (R : ℕ) :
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
  tauceti_so4_sl2_pgl2_group_schemes_proved k R

/-- **Theorem P2.3 (Pure Weight-$0$ Hodge Conjugation & Deligne's Mixed Hodge Strictness Lift; Prop. 2.4(1), Prop. 4.1, Lem. 5.1, Thm. 6.7(2)).**
1. *(Prop. 2.4(1) conjugation step):* In any pure weight-$0$ `TauCeti.Hodge.HodgeStructureOn W ω 0`,
   an $\omega$-fixed vector $x$ lies in `hs.F 0` iff it lies in `hs.piece 0` ($T^{0,0} = F^0 \cap \overline{F^0}$),
   and every $\omega$-stable subspace $U \le \mathrm{hs.F}\ 0$ satisfies $U \le \mathrm{hs.piece}\ 0$;
2. *(Tate twist filtration shift):* `(hs.tateTwist m).F p = hs.F (p + m)`;
3. *(Deligne's strictness lift for Mixed Hodge Structures):* For every morphism $f : M_1 \to M_2$
   of `TauCeti.Hodge.MixedHodgeStructure` and every filtration index $p \in \mathbb{Z}$,
   `LinearMap.range f.toLinearMap ⊓ M₂.F p = (M₁.F p).map f.toLinearMap`
   (every Hodge-filtered class in the interior cohomology image lifts to $\mathrm{Fil}^p$ of the
   smooth projective compactification). -/
theorem tauceti_hodge_f0_conjugation_and_strictness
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
      LinearMap.range f.toLinearMap ⊓ M₂.F p = (M₁.F p).map f.toLinearMap) :=
  tauceti_hodge_f0_conjugation_and_strictness_proved hs

/-- **Theorem P2.4 (Uniqueness of the Symplectic Invariant Form on $\mathrm{Sp}_4$; Prop. 2.3(2)).**
For `TauCeti`'s standard $4$-dimensional symplectic representation `stdSymplecticRep K 2`
over any field $K$ with $\operatorname{char} K \neq 2$:
1. `stdSymplecticBilinForm K 2` is nondegenerate and lies in `alternatingInvariantForms`;
2. `symmetricInvariantForms (stdSymplecticRep K 2) = ⊥`;
3. `Module.finrank K (invariantForms (stdSymplecticRep K 2)) = 1` (unique up to scalars). -/
theorem tauceti_sp4_unique_symplectic_form (K : Type*) [Field K] (hchar : (2 : K) ≠ 0) :
    TauCeti.stdSymplecticBilinForm K 2 ∈
      TauCeti.Representation.alternatingInvariantForms (TauCeti.stdSymplecticRep K 2) ∧
    (TauCeti.stdSymplecticBilinForm K 2).Nondegenerate ∧
    TauCeti.Representation.symmetricInvariantForms (TauCeti.stdSymplecticRep K 2) = ⊥ ∧
    Module.finrank K (TauCeti.Representation.invariantForms (TauCeti.stdSymplecticRep K 2)) = 1 :=
  tauceti_sp4_unique_symplectic_form_proved K hchar

/-- **Theorem P2.5 (Uniqueness of the Symmetric Orthogonal Form on $\mathrm{SL}_2 \times \mathrm{SL}_2$; Prop. 3.1 Step 4 & Thm. 6.6(2)).**
For the actual Kronecker representation `sl2ProdRep K` on $K^4$ over any field $K$ with
$\operatorname{char} K \neq 2$:
1. `so4BilinForm K` is nondegenerate and lies in `symmetricInvariantForms (sl2ProdRep K)`;
2. `alternatingInvariantForms (sl2ProdRep K) = ⊥`;
3. `Module.finrank K (invariantForms (sl2ProdRep K)) = 1` (unique up to scalars). -/
theorem tauceti_sl2_prod_unique_orthogonal_form (K : Type*) [Field K] (hchar : (2 : K) ≠ 0) :
    so4BilinForm K ∈ TauCeti.Representation.symmetricInvariantForms (sl2ProdRep K) ∧
    (so4BilinForm K).Nondegenerate ∧
    TauCeti.Representation.alternatingInvariantForms (sl2ProdRep K) = ⊥ ∧
    Module.finrank K (TauCeti.Representation.invariantForms (sl2ProdRep K)) = 1 :=
  tauceti_sl2_prod_unique_orthogonal_form_proved K hchar

/-- **Theorem P2.6 ($5$-Dimensional Primitive Exterior Square $W = \bigwedge^2_0 V$; Prop. 4.2).**
For every field $K$:
1. `Module.finrank K (primitiveExt2 K) = 5`;
2. Every $g \in \mathrm{Sp}_4(K)$ preserves `symplecticContraction K` (hence `ext2Matrix g.1`
   preserves `primitiveExt2 K`);
3. Scalar negation $-I_4$ acts trivially on $\bigwedge^2(K^4)$ (`ext2Matrix (-1) = 1`; no quotient
   group action is constructed here). -/
theorem tauceti_primitive_exterior_square_W (K : Type*) [Field K] :
    Module.finrank K (primitiveExt2 K) = 5 ∧
    (∀ (g : Matrix.symplecticGroup (Fin 2) K) (v : Fin 6 → K),
      symplecticContraction K (ext2Matrix g.1 *ᵥ v) = symplecticContraction K v) ∧
    (∀ (g : Matrix.symplecticGroup (Fin 2) K) (v : Fin 6 → K),
      v ∈ primitiveExt2 K → ext2Matrix g.1 *ᵥ v ∈ primitiveExt2 K) ∧
    ext2Matrix (-1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K) = 1 :=
  tauceti_primitive_exterior_square_W_proved K

/-- **Theorem P2.7 (Projective-to-Character-Twist Descent; Prop. 3.2 & Lemma 6.2).**
Let $H \trianglelefteq G$ be a normal subgroup and $\rho_1, \rho_2 : \mathrm{Representation}\ K\ G\ V$
on a nontrivial space ($V \neq 0$) such that every $H$-intertwining endomorphism of $\rho_1|_H$
is a scalar (`∀ T, (∀ h ∈ H, T ∘ ρ₁ h = ρ₁ h ∘ T) → ∃ c : K, T = c • id`).
If there is an $H$-equivariant linear isomorphism $A : V \simeq_K V$ intertwining $\rho_1|_H$
and $\rho_2|_H$, then there exists a **unique** character $\chi : G \to K^\times$ (trivial on $H$)
such that $A$ intertwines $\mathrm{charTwist}\ \chi\ \rho_1$ and $\rho_2$ on ALL of $G$. -/
theorem tauceti_projective_twist_descent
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
        (ρ₂ g).comp A.toLinearMap) :=
  tauceti_projective_twist_descent_proved H ρ₁ ρ₂ hschur A hA

/-- **Theorem P2.8 (Sign-Character Block-Swap Self-Twist; Prop. 3.1 Step 3 & Prop. 6.1).**
Given a subgroup $H \le G$, a character $\eta : G \to K^\times$ taking value $+1$ on $H$ and $-1$
off $H$, and a representation $\rho : \mathrm{Representation}\ K\ G\ V$ with complementary
subspaces $V = W_1 \oplus W_2$ stabilized by $H$ and swapped by elements outside $H$ (no
properness or index-$2$ claim on $H$ is asserted here), $\rho$ is isomorphic as a
$G$-representation to `charTwist η ρ`. -/
theorem tauceti_clifford_index2_self_twist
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
        (Representation.charTwist η ρ g).comp Φ.toLinearMap :=
  tauceti_clifford_index2_self_twist_proved H η hη_mem hη_nmem ρ W₁ W₂ hcompl hH_W₁ hH_W₂ hswap₁ hswap₂

/-! ### Lane B (Theorems 9--16): Semialgebraic Volumes, Matrix Coefficients, Field-Level Transcendence, and Tannaka -/

/-- **Theorem P2.9 (Real-Coefficient Semialgebraic Volume Properties via `TauCeti.IsSemialgebraic`; §1.2, Lemma 5.1).**
Using `TauCeti.IsSemialgebraic` over $\mathbb{R}$ (arbitrary real polynomial coefficients —
not restricted to $k_{\mathbb{R}}$-semialgebraic Wan realizations) and Lebesgue measure:
1. Every real number $x \in \mathbb{R}$ is realized as a $1$-dimensional real semialgebraic volume
   (`HasRealSemialgebraicVolume 1 x`, via the interval $[0, |x|]$);
2. *(Unit-interval padding):* `HasRealSemialgebraicVolume m x → HasRealSemialgebraicVolume (m + 1) x`;
3. *(Product bound):* `HasRealSemialgebraicVolume m₁ x₁ → HasRealSemialgebraicVolume m₂ x₂ → HasRealSemialgebraicVolume (m₁ + m₂) (x₁ * x₂)`;
4. *(Disjoint union additivity):* Disjoint measurable semialgebraic sets in $\mathbb{R}^m$ have
   semialgebraic union with additive Lebesgue measure. -/
theorem tauceti_semialgebraic_wan_volumes :
    (∀ x : ℝ, HasRealSemialgebraicVolume 1 x) ∧
    (∀ (m : ℕ) (x : ℝ), HasRealSemialgebraicVolume m x → HasRealSemialgebraicVolume (m + 1) x) ∧
    (∀ (m₁ m₂ : ℕ) (x₁ x₂ : ℝ),
      HasRealSemialgebraicVolume m₁ x₁ → HasRealSemialgebraicVolume m₂ x₂ →
      HasRealSemialgebraicVolume (m₁ + m₂) (x₁ * x₂)) ∧
    (∀ (m : ℕ) (S₁ S₂ : Set (Fin m → ℝ)),
      TauCeti.IsSemialgebraic S₁ → TauCeti.IsSemialgebraic S₂ →
      MeasurableSet S₁ → MeasurableSet S₂ → Disjoint S₁ S₂ →
      TauCeti.IsSemialgebraic (S₁ ∪ S₂) ∧
      MeasureTheory.volume (S₁ ∪ S₂) = MeasureTheory.volume S₁ + MeasureTheory.volume S₂) :=
  tauceti_semialgebraic_wan_volumes_proved

/-- **Theorem P2.10 (Matrix-Coefficient Right-Translation Representation; Lemma 5.2).**
For any group $G$, representation $\rho : \mathrm{Representation}\ K\ G\ V$, and functional
$\lambda \in V^\vee$, the map $T(w) := (g \mapsto \lambda(\rho(g) w))$:
1. Is $G$-equivariant from $\rho$ to `rightRegularRep K G`;
2. Maps the $G$-orbit of $v$ onto the right-translation orbit of `matrixCoeff ρ λ v`;
3. Whenever $\rho$ is irreducible (`ρ.IsIrreducible`) and `matrixCoeff ρ λ v ≠ 0`, $T$ is
   injective, giving a $G$-equivariant isomorphism from $\rho$ onto `LinearMap.range T`. -/
theorem tauceti_matrix_coeff_right_translation
    {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) (lam : Module.Dual K V) :
    let T : V →ₗ[K] (G → K) :=
      { toFun := fun w g => lam (ρ g w)
        map_add' := fun w₁ w₂ => by ext g; simp
        map_smul' := fun c w => by ext g; simp }
    (∀ (h : G) (w : V), T (ρ h w) = rightRegularRep K G h (T w)) ∧
    (∀ (v : V), T v = matrixCoeff ρ lam v) ∧
    (∀ (v : V), ρ.IsIrreducible → matrixCoeff ρ lam v ≠ 0 → Function.Injective T) :=
  tauceti_matrix_coeff_right_translation_proved ρ lam

/-- **Theorem P2.11 (Field-Level Algebraic Independence under Scaling and Tate-Power Shifts; Thm. 2(2), Cor. 6.5, Thm. 6.7(3)).**
Over any field extension $C / K$, if $(t, (y_i)_{i \in \iota})$ is `AlgebraicIndependent K`,
then for ANY nonzero algebraic scalars $\lambda_i \in K^\times$ and ANY integer exponents
$e_i \in \mathbb{Z}$, the shifted family $(t, (\text{algebraMap } K\ C\ \lambda_i \cdot t^{e_i} \cdot y_i)_{i \in \iota})$
is **still `AlgebraicIndependent K`** over $K$. -/
theorem tauceti_alg_indep_scaling_and_tate_shift
    {K C ι : Type*} [Field K] [Field C] [Algebra K C]
    (t : C) (y : ι → C)
    (hind : AlgebraicIndependent K (Option.elim' t y))
    (lam : ι → K) (hlam : ∀ i, lam i ≠ 0) (e : ι → ℤ) :
    AlgebraicIndependent K
      (Option.elim' t (fun i => algebraMap K C (lam i) * t ^ (e i) * y i)) :=
  tauceti_alg_indep_scaling_and_tate_shift_proved t y hind lam hlam e

/-- **Theorem P2.12 (Actual Fraction-Field & Subfield No-$h$-th-Root Theorem; Thm. 3(2), §5.2 line 428).**
1. In `FractionRing (MvPolynomial (Fin 2) K)`, for every $h \ge 2$, $\lambda \in K^\times$,
   and $b \in \mathbb{Z}$, no element $x \in \mathrm{FractionRing}(K[t, q])$ satisfies
   $x^h = \lambda \cdot t^b \cdot q$;
2. Consequently, in ANY field extension $C / K$ with `AlgebraicIndependent K ![t, q]`,
   no element $x \in \mathrm{IntermediateField.adjoin}\ K\ \{t, q\}$ satisfies
   $x^h = \text{algebraMap } K\ C\ \lambda \cdot t^b \cdot q$. -/
theorem tauceti_fraction_field_no_hth_root
    {K C : Type*} [Field K] [Field C] [Algebra K C]
    (h : ℕ) (hh : 2 ≤ h) (lam : K) (hlam : lam ≠ 0) (b : ℤ) :
    (∀ x : FractionRing (MvPolynomial (Fin 2) K),
      let ιF := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
      x ^ h ≠ ιF (MvPolynomial.C lam) * (ιF (MvPolynomial.X 0)) ^ b * ιF (MvPolynomial.X 1)) ∧
    (∀ (t q : C), AlgebraicIndependent K (![t, q] : Fin 2 → C) →
      ∀ x ∈ IntermediateField.adjoin K ({t, q} : Set C),
        x ^ h ≠ algebraMap K C lam * t ^ b * q) :=
  tauceti_fraction_field_no_hth_root_proved h hh lam hlam b

/-- **Theorem P2.13 (General Multi-Variable Polynomial Weighted Degree & Exact Wan Degree; Thm. 3(1) / Thm. 5.3).**
For any finite coordinate set $\iota$ with positive costs `cost : ι → ℕ` and any field $K$:
1. For any nonzero polynomials $f, g \in K[t, \mathcal{Z}]$,
   `weightedPolyDeg cost (f * g) = weightedPolyDeg cost f + weightedPolyDeg cost g`;
2. Given any degree function `wanDeg : MvPolynomial (Option ι) K → WithTop ℕ` satisfying the
   split Lemma 5.1 upper realization bound (`wanDeg f ≤ 1 + weightedPolyDeg cost f`) and
   Lemma 5.2 multi-homogeneous translation-test lower bound (for every monomial $m \in f.\mathrm{support}$,
   `wanDeg f ≤ N → m none + ∑ i, m (some i) * cost i ≤ N - 1`), EVERY nonzero polynomial
   $f \in K[t, \mathcal{Z}]$ has exact Wan degree `wanDeg f = 1 + weightedPolyDeg cost f`. -/
theorem tauceti_general_polynomial_wan_degree
    {ι K : Type*} [Fintype ι] [Field K] (cost : ι → ℕ) :
    (∀ f g : MvPolynomial (Option ι) K, f ≠ 0 → g ≠ 0 →
      weightedPolyDeg cost (f * g) = weightedPolyDeg cost f + weightedPolyDeg cost g) ∧
    (∀ (wanDeg : MvPolynomial (Option ι) K → WithTop ℕ),
      (∀ f : MvPolynomial (Option ι) K, f ≠ 0 →
        wanDeg f ≤ ((1 + weightedPolyDeg cost f : ℕ) : WithTop ℕ)) →
      (∀ (f : MvPolynomial (Option ι) K) (N : ℕ),
        wanDeg f ≤ (N : WithTop ℕ) →
        ∀ m ∈ f.support, (m none + ∑ i : ι, m (some i) * cost i : ℤ) ≤ (N : ℤ) - 1) →
      ∀ f : MvPolynomial (Option ι) K, f ≠ 0 →
        wanDeg f = ((1 + weightedPolyDeg cost f : ℕ) : WithTop ℕ)) :=
  tauceti_general_polynomial_wan_degree_proved cost

/-- **Theorem P2.14 (Field-Level Yoshida $\mathbb{F}_2$-Affine Basis Power Relation & Conditional Independence Transfer; Thm. 4(3) / Thm. 6.7(3)).**
Over any field extension $C / K$ with nonzero $t, c_\tau^+, c_\tau^- \in C^\times$ ($\tau : \mathrm{Fin}\ d$,
nontrivial signature dimension when $d > 0$):
1. Every Yoshida signed product $u(\varepsilon) := \mathrm{yoshidaProduct}\ c^+\ c^-\ \varepsilon$
   lies in `IntermediateField.adjoin K (Set.range gen)` (generated over $K$ by $t$,
   $P_0 := \prod_\tau c_\tau^-$, and $r_\tau := c_\tau^+ / c_\tau^-$);
2. For every $\mathbb{F}_2$-affine basis $\varepsilon : \mathrm{Fin}(d+1) \to (\mathrm{Fin}\ d \to \mathbb{F}_2)$
   and every $\eta : \mathrm{Fin}\ d \to \mathbb{F}_2$, there exist an odd integer $D \neq 0$
   and integer exponents $a_0, \dots, a_d \in \mathbb{Z}$ such that
   $u(\eta)^D = \prod_{j=0}^d u(\varepsilon_j)^{a_j}$;
3. *(Conditional on generator independence `AlgebraicIndependent K gen`):* for every
   $\mathbb{F}_2$-affine basis $\varepsilon_0, \dots, \varepsilon_d$, the $d + 2$ elements
   $(t, u(\varepsilon_0), \dots, u(\varepsilon_d))$ — and any shifted proportional elements
   $(t, (\lambda_j \cdot t^{d m_j} \cdot u(\varepsilon_j))_j)$ ($\lambda_j \in K^\times$) —
   are `AlgebraicIndependent K` over $K$. -/
theorem tauceti_yoshida_affine_basis_field_indep
    {K C : Type*} [Field K] [Field C] [Algebra K C]
    {d : ℕ} (t : C) (cPlus cMinus : Fin d → C)
    (ht : t ≠ 0) (hcP : ∀ τ, cPlus τ ≠ 0) (hcM : ∀ τ, cMinus τ ≠ 0) :
    let P₀ : C := ∏ τ : Fin d, cMinus τ
    let r : Fin d → C := fun τ => cPlus τ / cMinus τ
    let gen : Option (Option (Fin d)) → C := Option.elim' t (Option.elim' P₀ r)
    (∀ ε : Fin d → ZMod 2,
      yoshidaProduct cPlus cMinus ε ∈ IntermediateField.adjoin K (Set.range gen)) ∧
    (∀ (ε : Fin (d + 1) → (Fin d → ZMod 2)), IsF2AffineBasis ε →
      (∀ η : Fin d → ZMod 2,
        ∃ (D : ℤ) (a : Fin (d + 1) → ℤ), D % 2 ≠ 0 ∧
          (yoshidaProduct cPlus cMinus η) ^ D =
            ∏ j : Fin (d + 1), (yoshidaProduct cPlus cMinus (ε j)) ^ (a j)) ∧
      (AlgebraicIndependent K gen →
        AlgebraicIndependent K (Option.elim' t (fun j => yoshidaProduct cPlus cMinus (ε j))) ∧
        ∀ (lam : Fin (d + 1) → K), (∀ j, lam j ≠ 0) → ∀ (m : Fin (d + 1) → ℕ),
          AlgebraicIndependent K
            (Option.elim' t (fun j =>
              algebraMap K C (lam j) * t ^ (d * m j) * yoshidaProduct cPlus cMinus (ε j))))) :=
  tauceti_yoshida_affine_basis_field_indep_proved t cPlus cMinus ht hcP hcM

/-- **Theorem P2.15 (Tannakian Group-Point Reconstruction for $\mathrm{Sp}_4$ and $\mathrm{SO}_4$; §2.3, §5.1, §7.2).**
Applies `TauCeti.Tannaka.Reconstruction` directly to the coordinate Hopf algebras of
$\mathrm{Sp}_4$ and $\mathrm{SO}_4$ over any field $k$:
1. Every tensor automorphism $\eta$ of the fiber functor yields a multiplicative global functional
   `globalFunctional k H A η (x * y) = globalFunctional k H A η x * globalFunctional k H A η y`;
2. Reconstructing a group point from its induced tensor automorphism recovers the exact group point
   `reconstructedPoint k H A (fgPointTensorIso k H A g) = g`. -/
theorem tauceti_tannaka_reconstruction_point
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
         (TauCeti.Tannaka.fgPointTensorIso k H A g) = g)) :=
  tauceti_tannaka_reconstruction_point_proved k A

/-- **Theorem P2.16 (Actual `IntermediateField` Transcendence-Basis Tower Law & Conditional Squeeze; Cor. 7.3 / Thm. 5(2)).**
For any tower of fields $K \le E \le F$ (with $E : \mathrm{IntermediateField}\ K\ F$):
1. If `b₁ : Fin a → E` is a transcendence basis of $E / K$ and `b₂ : Fin b → F` is a transcendence
   basis of $F / E$, then `Sum.elim (fun i => (b₁ i : F)) b₂` is a transcendence basis of $F / K$,
   forcing $a + b = c$ for any transcendence basis `b₃ : Fin c → F` of $F / K$;
2. Given dimension bounds $a \le d_C$, $b \le d_U - d_C$, $c = d_U$, and $d_C \le d_U$, forces $a = d_C$. -/
theorem tauceti_intermediate_field_tower_law
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (E : IntermediateField K F)
    {a b c : ℕ}
    (b₁ : Fin a → E) (hb₁ : IsTranscendenceBasis K b₁)
    (b₂ : Fin b → F) (hb₂ : IsTranscendenceBasis E b₂)
    (b₃ : Fin c → F) (hb₃ : IsTranscendenceBasis K b₃) :
    IsTranscendenceBasis K (Sum.elim (fun i => (b₁ i : F)) b₂) ∧
    a + b = c ∧
    (∀ d_C d_U : ℕ, a ≤ d_C → b ≤ d_U - d_C → c = d_U → d_C ≤ d_U → a = d_C) :=
  tauceti_intermediate_field_tower_law_proved E b₁ hb₁ b₂ hb₂ b₃ hb₃

end SiegelHilbert118TauCeti
end
end
