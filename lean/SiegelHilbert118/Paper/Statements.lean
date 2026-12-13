/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import SiegelHilbert118.Defs.Basic
public import SiegelHilbert118.Defs.Hypotheses
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
import SiegelHilbert118.Proofs.Section2_3_Siegel
import SiegelHilbert118.Proofs.Section4_5_StandardL
import SiegelHilbert118.Proofs.Section6_HilbertAsai
import SiegelHilbert118.Proofs.Section7_Disjointness

/-! # Paper Statements for *Siegel $\mathrm{GSp}_4$ and Hilbert Automorphic Motives*

Single-writer statement catalog covering every numbered Theorem, Proposition, Lemma, and
Corollary of the paper (Sections 1--7), cleanly separating:
1. Unconditional pure-Mathlib theorems (Lie algebra dimensions, permutation centralizer
   `C_{S_4}((01)(23)) ≃ D_8`, even-Lagrangian obstruction, `SL_2 × SL_2` alternating-form
   obstruction, `Sym^3 ⊗ det⁻¹` rigidity, `GL_4`-to-`Sp_4` lift, inner-twist orbit count,
   Petersson quadric & complementary-minor identities, Böcherer critical characterization,
   Darboux multi-form `AlgebraicIndependent`, quadric irreducibility/injectivity & UFD
   no-`h`-th-root theorem, `Spin_4 -> SO_4` kernel & `so_4` dimension, `𝔽₂`-affine basis
   odd-determinant & lattice theorem, Segre `2 × 2` flattening minors & partial-conjugate
   basis, Lie-type & adjoint Sen-weight separation, and concrete non-vacuity witnesses);
2. Conditional phase-transition and dimensional-reduction theorems derived from the split
   external-input records in `SiegelHilbert118/Defs/Hypotheses.lean` (with exact partial
   scope noted on every declaration). -/

@[expose] public section
noncomputable section

namespace SiegelHilbert118

open Matrix Finset

/-! ### Sections 2--3: Compatible Presentations, All-Prime $\mathrm{GSp}_4$ Monodromy, MT, and GPC -/

/-- **Proposition 2.1 (Stratum Hodge--Tate Bounds & Suspension Shifts; §2.1, lines 94--98).**
Line-bundle suspension shifts dimension to $n + c$ and cohomological degree to $a + c$, and
every smooth projective stratum $H^{a-r-q}(\overline{D}^{(r)} \cap P^{(q)})(-q)$ with
$r + q \le a, n$ has shifted Hodge--Tate indices inside $[q, a - r] \cap [q, n - r] \subseteq [0, a] \cap [0, n]$. -/
theorem prop_2_1_snc_suspension
    (inp : SNCSuspensionInput)
    (r q h : ℕ)
    (hrq_a : r + q ≤ inp.a) (hrq_n : r + q ≤ inp.n)
    (hh_stratum : h ≤ inp.a - r - q ∧ h ≤ inp.n - r - q) :
    inp.suspended_dim = inp.n + inp.c ∧
    inp.suspended_deg = inp.a + inp.c ∧
    q ≤ h + q ∧ h + q ≤ inp.a - r ∧ h + q ≤ inp.n - r ∧
    h + q ≤ inp.a ∧ h + q ≤ inp.n :=
  prop_2_1_snc_suspension_proved inp r q h hrq_a hrq_n hh_stratum

/-- **Proposition 2.2 (Interior Cohomology Weight & Dimension Core; §2.1, lines 100--111).**
For a genus-$2$ Siegel form of weight $(k_1, k_2)$ with fiber power $m = k_1 + k_2 - 6$,
the interior cohomology has pure weight $3 + m = w$, rational dimension $4 [E : \mathbb{Q}]$,
and $\dim_E W_{\mathrm{top}}^2 = m_\pi^2$ (splitting $D \cong M_{m_\pi}(E)$). -/
theorem prop_2_2_interior_cohomology
    (wt : SiegelWeight)
    (inp : InteriorCohomologyInput)
    (hdS : inp.d_S = 3) (hq : inp.q_rel = wt.k₁ + wt.k₂ - 6) (hrank : inp.blockRank = 4) :
    inp.d_S + inp.q_rel = wt.w ∧
    inp.totalQDim = 4 * inp.coeffDeg ∧
    inp.dim_W_top ^ 2 = inp.mult * inp.mult :=
  prop_2_2_interior_cohomology_proved wt inp hdS hq hrank

/-- **Proposition 2.3 (Betti $F_\infty$ Symplectic Multiplier & Complementary Lagrangians; §2.2, lines 117--127).**
On $K^4$ ($\operatorname{char} K \neq 2$) with standard symplectic form $J$ and Betti involution
$F_\infty = \operatorname{diag}(1, 1, -1, -1)$:
1. $F_\infty^\top J F_\infty = -J$ (odd similitude multiplier $\nu(c) = -1$);
2. Both $+1$ and $-1$ eigenspaces of $F_\infty$ are isotropic (Lagrangian) for $J$;
3. Every vector $v \in K^4$ decomposes as $v = v_+ + v_-$ into $F_\infty$-eigenvectors. -/
theorem prop_2_3_symplectic_pairing
    (K : Type*) [Field K] (hchar : (2 : K) ≠ 0) :
    (bettiFInf K).transpose * symplecticJ K * bettiFInf K = -(symplecticJ K) ∧
    (∀ x y : Fin 4 → K,
      bettiFInf K *ᵥ x = x → bettiFInf K *ᵥ y = y →
      dotProduct x (symplecticJ K *ᵥ y) = 0) ∧
    (∀ x y : Fin 4 → K,
      bettiFInf K *ᵥ x = -x → bettiFInf K *ᵥ y = -y →
      dotProduct x (symplecticJ K *ᵥ y) = 0) ∧
    (∀ v : Fin 4 → K, ∃ v_p v_m : Fin 4 → K,
      v = v_p + v_m ∧ bettiFInf K *ᵥ v_p = v_p ∧ bettiFInf K *ᵥ v_m = -v_m) :=
  prop_2_3_symplectic_pairing_proved K hchar

/-- **Proposition 2.4 ($F^0$-Orbit Stabilizer Normality & Reductive Ideal Criterion; §2.3, lines 133--142).**
1. *(Stabilizer normality):* Given any group $G$ acting on $T$ preserving `orb.isHodge`,
   $G$ normalizes the pointwise stabilizer of all Hodge classes;
2. *(Semisimple ideal + Tate quotient criterion):* In a `ReductiveIdealSystem R`, nontriviality
   of $\mu_{\mathrm{Hdg}}$ on every simple ideal and on $G / G^{\mathrm{der}} \cong \mathbb{G}_m$
   forces `mtIdeals = Finset.univ`, `mtTorusDim = 1`, and $\dim \operatorname{MT} = 1 + \sum_{j=1}^R d_j$. -/
theorem prop_2_4_f0_normality
    {G T : Type*} [Group G] [MulAction G T]
    (orb : F0OrbitInput G T)
    {R : ℕ} (sys : ReductiveIdealSystem R) :
    (∀ g h : G,
      (∀ v : T, orb.isHodge v → h • v = v) →
      (∀ v : T, orb.isHodge v → (g * h * g⁻¹) • v = v)) ∧
    sys.mtIdeals = Finset.univ ∧
    sys.mtTorusDim = 1 ∧
    sys.mtTorusDim + ∑ j ∈ sys.mtIdeals, sys.idealDim j = 1 + ∑ j : Fin R, sys.idealDim j :=
  prop_2_4_f0_normality_proved orb sys

/-- **Pure Mathlib Lie-Algebra Dimension Theorem (§1.3, §3.1--3.3).**
Over any field $K$ with $\operatorname{char} K \neq 2$, $\dim_K \mathfrak{sp}_4(K) = 10$
and $\dim_K \mathfrak{gsp}_4(K) = 11$. -/
theorem sp4_finrank
    (K : Type*) [Field K] (hchar : (2 : K) ≠ 0) :
    Module.finrank K (sp4LieSubmodule K) = 10 ∧
    Module.finrank K (gsp4LieSubmodule K) = 11 :=
  sp4_finrank_proved K hchar

/-- **Pure Mathlib Even-Lagrangian Obstruction (Proposition 3.1, Steps 1--2; lines 156--166).**
For any cohomological Siegel weight $(k_1, k_2)$ with $k_1 \ge k_2 \ge 3$ and $w = k_1 + k_2 - 3$:
1. The four Hodge--Tate indices are strictly increasing: $0 < k_2 - 2 < k_1 - 1 < w$;
2. None of the four indices equals $w / 2$ ($2 h \neq w$ for all four indices);
3. If two distinct indices sum to $w$, then reflecting by $w - \cdot$ reproduces the exact same
   pair $\{w - a_1, w - b_1\} = \{a_1, b_1\}$, violating distinctness of a $2 + 2$ split. -/
theorem even_lagrangian_obstruction (wt : SiegelWeight) :
    (0 < wt.k₂ - 2 ∧ wt.k₂ - 2 < wt.k₁ - 1 ∧ wt.k₁ - 1 < wt.w) ∧
    (∀ i : Fin 4, 2 * wt.htIndices i ≠ wt.w) ∧
    (∀ i j : Fin 4, i ≠ j → wt.htIndices i + wt.htIndices j = wt.w →
      wt.w - wt.htIndices i = wt.htIndices j ∧ wt.w - wt.htIndices j = wt.htIndices i) :=
  even_lagrangian_obstruction_proved wt

/-- **Pure Mathlib Permutation Centralizer Theorem (Proposition 3.1, Step 3; lines 170--174).**
For $\iota = (0\ 1)(2\ 3) \in S_4$:
1. $\iota^2 = 1$ and $\iota$ has no fixed points;
2. $|C_{S_4}(\iota)| = 8$ (strictly ruling out $A_4$ of order $12$ and $S_4$ of order $24$);
3. $C_{S_4}(\iota) \simeq D_8$ (`DihedralGroup 4`);
4. Every $\sigma \in C_{S_4}(\iota)$ preserves the $2$-block partition $\{\{0, 1\}, \{2, 3\}\}$;
5. Every transitive subgroup $\Gamma \le C_{S_4}(\iota)$ has a block-stabilizer subgroup of index $2$. -/
theorem centralizer_double_transposition_d8 :
    doubleTransposition ^ 2 = 1 ∧
    (∀ x : Fin 4, doubleTransposition x ≠ x) ∧
    Nat.card centralizerDoubleTransp = 8 ∧
    Nonempty (centralizerDoubleTransp ≃* DihedralGroup 4) ∧
    (∀ σ ∈ centralizerDoubleTransp, PreservesTwoBlockPartition σ) ∧
    (∀ Γ : Subgroup (Equiv.Perm (Fin 4)),
      Γ ≤ centralizerDoubleTransp →
      (∀ x y : Fin 4, ∃ g ∈ Γ, g x = y) →
      ∃ H : Subgroup Γ, H.index = 2 ∧ ∀ g ∈ H, block01.image (g : Equiv.Perm (Fin 4)) = block01) :=
  centralizer_double_transposition_d8_proved

/-- **Pure Mathlib $\mathrm{SL}_2 \times \mathrm{SL}_2$ Alternating-Form Obstruction (Proposition 3.1, Step 4; line 178).**
Over any field $K$ with $\operatorname{char} K \neq 2$, every skew-symmetric bilinear form on
$K^2 \otimes K^2 \cong K^4$ invariant under $\mathrm{SL}_2(K) \times \mathrm{SL}_2(K)$ is $0$,
whereas `so4FormS K` is symmetric and nondegenerate ($\det S = 1$). -/
theorem sl2_prod_no_alternating_form
    (K : Type*) [Field K] (hchar : (2 : K) ≠ 0) :
    (∀ B : Matrix (Fin 4) (Fin 4) K,
      B.transpose = -B →
      (∀ A C : Matrix (Fin 2) (Fin 2) K, A.det = 1 → C.det = 1 →
        (kronecker2x2 A C).transpose * B * kronecker2x2 A C = B) →
      B = 0) ∧
    (so4FormS K).transpose = so4FormS K ∧
    (so4FormS K).det = 1 :=
  sl2_prod_no_alternating_form_proved K hchar

/-- **Pure Mathlib $\operatorname{Sym}^3 \otimes \det^{-1}$ Rigidity Theorem (Proposition 3.1, Step 4; lines 182--187).**
Over any field $K$ with $\operatorname{char} K \neq 2, 3$:
1. $\Phi(A) = (\det A)^{-1} \operatorname{Sym}^3(A)$ is multiplicative on $\mathrm{GL}_2(K)$ with $\Phi(I_2) = I_4$;
2. $\Phi(A)^\top J_{\mathrm{sym3}} \Phi(A) = (\det A) J_{\mathrm{sym3}}$ (exact similitude $\det A$);
3. $\Phi$ is injective on $\mathrm{GL}_2(K)$: $\det A \neq 0 \wedge \Phi(A) = I_4 \implies A = I_2$;
4. Arithmetic-progression obstruction: if the Siegel Hodge--Tate indices $\{0, k_2 - 2, k_1 - 1, w\}$
   form an arithmetic progression, then $k_1 = 2k_2 - 3$, impossible for every scalar weight $\kappa \ge 4$. -/
theorem sym3_phi_embedding_rigidity
    (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    sym3Phi (1 : Matrix (Fin 2) (Fin 2) K) = 1 ∧
    (∀ A B : Matrix (Fin 2) (Fin 2) K, A.det ≠ 0 → B.det ≠ 0 →
      sym3Phi (A * B) = sym3Phi A * sym3Phi B) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) K, A.det ≠ 0 →
      (sym3Phi A).transpose * sym3J K * sym3Phi A = A.det • sym3J K) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) K, A.det ≠ 0 → sym3Phi A = 1 → A = 1) ∧
    (∀ wt : SiegelWeight,
      (wt.k₂ - 2) - 0 = (wt.k₁ - 1) - (wt.k₂ - 2) → wt.k₁ = 2 * wt.k₂ - 3) ∧
    (∀ κ : ℕ, 4 ≤ κ → κ ≠ 2 * κ - 3) :=
  sym3_phi_embedding_rigidity_proved K h2 h3

/-- **Pure Mathlib Inner-Twist Orbit Count (§3.3 line 227 & §6.2 line 508).**
If a finite group $\Gamma$ acts freely on a finite set $S$ (modeling $\Gamma_\pi \le \operatorname{Aut}(E)$
acting freely on $\operatorname{Hom}(E, k)$ of size $[E : \mathbb{Q}]$), then
$|\Gamma| \cdot |S / \Gamma| = |S|$. -/
theorem inner_twist_orbit_count
    {Γ S : Type*} [Group Γ] [Fintype Γ] [Fintype S] [MulAction Γ S]
    (hfree : ∀ (g : Γ) (x : S), g • x = x → g = 1) :
    Fintype.card Γ * Nat.card (Quotient (MulAction.orbitRel Γ S)) = Fintype.card S :=
  inner_twist_orbit_count_proved hfree

/-- **Proposition 3.1 (Single-Form Siegel Monodromy Dimension Core; §3.1, lines 152--187).**
Given `SiegelCollectionInput` at $R = 1$, combining with `sp4_finrank` gives
$\dim G_\ell^\circ(\rho) = 11$ for every prime $\ell \ge 2$. -/
theorem prop_3_1_single_siegel_monodromy
    (inp : SiegelCollectionInput) (hR1 : inp.R = 1) :
    ∀ ℓ : ℕ, Nat.Prime ℓ → inp.monodromyDim ℓ = 11 :=
  prop_3_1_single_siegel_monodromy_proved inp hR1

/-- **Proposition 3.2 (Multi-Form Siegel Monodromy Dimension Core; §3.2, lines 190--198).**
Given `SiegelCollectionInput` with $R = R_{\mathrm{Siegel}}$ spin-transfer twist classes,
combining with `sp4_finrank` gives $\dim G_\ell^\circ(M) = 1 + 10 R$ for every prime $\ell \ge 2$. -/
theorem prop_3_2_multi_siegel_monodromy
    (inp : SiegelCollectionInput) :
    ∀ ℓ : ℕ, Nat.Prime ℓ → inp.monodromyDim ℓ = 1 + 10 * inp.R :=
  prop_3_2_multi_siegel_monodromy_proved inp

/-- **Proposition 3.3 ($\mathrm{GL}_4$-to-$\mathrm{Sp}_4$ Conjugacy Lift Identity; §3.2, lines 200--208).**
If $h \in \mathrm{GL}_4(K)$ conjugates $\varphi_1$ to $\varphi_2$ with $J' = h^\top J h$,
$M = J^{-1} J'$, and $a \in \mathrm{GL}_4(K)$ satisfies $a^2 = M$, $a^\top J = J a$, and
$a \varphi_1 = \varphi_1 a$, then $u := h a^{-1}$ lies in $\mathrm{Sp}_4(K)$ ($u^\top J u = J$)
and satisfies $u \varphi_1 a = h \varphi_1$ (equivalently $u \varphi_1 u^{-1} = h \varphi_1 h^{-1}$). -/
theorem prop_3_3_gl4_to_sp4_lift
    (K : Type*) [Field K]
    (h a aInv φ₁ : Matrix (Fin 4) (Fin 4) K)
    (ha_left : aInv * a = 1) (ha_right : a * aInv = 1)
    (ha_sq : a * a = -(symplecticJ K) * (h.transpose * symplecticJ K * h))
    (ha_sym : a.transpose * symplecticJ K = symplecticJ K * a)
    (ha_comm : a * φ₁ = φ₁ * a) :
    IsSp4 (h * aInv) ∧
    (h * aInv) * φ₁ * a = h * φ₁ :=
  prop_3_3_gl4_to_sp4_lift_proved K h a aInv φ₁ ha_left ha_right ha_sq ha_sym ha_comm

/-- **Theorem 1 (Dimensional & Kurokawa Core of All-Prime Siegel MT & GPC; §1.3, §§2--3, lines 39--43, 212--228).**
Partial/dimensional reduction of Theorem 1: from `SiegelCollectionInput`, `sp4_finrank`, and
`prop_2_4_f0_normality`, derives $\dim G_\ell^\circ(M) = \dim \operatorname{MT}(M) = \dim G_k(M) = \operatorname{trdeg}_k k(P_M) = 1 + 10 R_{\mathrm{Siegel}}$
(giving exact $11$ for $R = 1$) and verifies Kurokawa's $\Upsilon_{20}$ weight $w = 37$ and
non-arithmetic-progression Hodge--Tate indices $\{0, 18, 19, 37\}$. (Scheme-level subgroup
equality $G_\ell^\circ(M) = \operatorname{MT}(M)_{\mathbb{Q}_\ell}$ is outside this dimensional core.) -/
theorem thm_1_siegel_mt_gpc
    (inp : SiegelCollectionInput) :
    (∀ ℓ : ℕ, Nat.Prime ℓ → inp.monodromyDim ℓ = 1 + 10 * inp.R) ∧
    inp.mtDim = 1 + 10 * inp.R ∧
    inp.noriDim = 1 + 10 * inp.R ∧
    inp.trdeg = 1 + 10 * inp.R ∧
    (inp.R = 1 → inp.trdeg = 11 ∧ inp.mtDim = 11) ∧
    (kurokawa20Weight.w = 37 ∧
     kurokawa20Weight.htIndices = ![0, 18, 19, 37] ∧
     (kurokawa20Weight.htIndices 1 - kurokawa20Weight.htIndices 0 ≠
      kurokawa20Weight.htIndices 2 - kurokawa20Weight.htIndices 1)) :=
  thm_1_siegel_mt_gpc_proved inp

/-! ### Sections 4--5: Petersson Pairing, Standard $L$-Values, Darboux Independence, and Effectiveness -/

/-- **Proposition 4.1 (Algebraic Holomorphic Vector and Petersson Quadric; §4.1, lines 255--278).**
1. *(Pure Mathlib matrix identity):* For every $X = (a_1, a_2, c_1, c_2)^\top \in C^4$,
   $X^\top J F_\infty X = -2 (a_1 c_1 + a_2 c_2)$;
2. *(Pure Mathlib inverse symplectic formula):* $P^\top J P = t^w J \implies (t^{-w}(-J) P^\top J) P = I_4$;
3. From `SiegelStdLInput`, derives $q \sim t^{2w} I \sim t^{2w + 3} N$. -/
theorem prop_4_1_petersson_quadric
    {C : Type*} [Field C] {k : Subfield C}
    (inp : SiegelStdLInput C k) :
    (∀ a₁ a₂ c₁ c₂ : C,
      let X : Fin 4 → C := ![a₁, a₂, c₁, c₂]
      dotProduct X ((symplecticJ C * bettiFInf C) *ᵥ X) = -2 * (a₁ * c₁ + a₂ * c₂)) ∧
    ((inp.t ^ (2 * inp.κ - 3))⁻¹ • (-(symplecticJ C) * inp.P.transpose * symplecticJ C)) * inp.P = 1 ∧
    AlgProportional k (peterssonQuadric inp.P) (inp.t ^ (2 * (2 * inp.κ - 3)) * inp.I_norm) ∧
    AlgProportional k (peterssonQuadric inp.P) (inp.t ^ (2 * (2 * inp.κ - 3) + 3) * inp.N_norm) :=
  prop_4_1_petersson_quadric_proved inp

/-- **Proposition 4.2 (Complementary-Minor Identity; §4.2, lines 288--304).**
Pure Mathlib matrix identity over ANY commutative ring $R$: for every scalar $\mu \in R$ and
$P \in M_4(R)$ satisfying $P J P^\top = \mu J$,
$$\det(a, A_2)\det(c, D_2) - \det(a, B_2)\det(c, C_2) \;=\; \mu \cdot (a^\top c) \;=\; \mu \cdot q(P).$$ -/
theorem prop_4_2_complementary_minor
    {R : Type*} [CommRing R] (μ : R) (P : Matrix (Fin 4) (Fin 4) R)
    (hP : P * symplecticJ R * P.transpose = μ • symplecticJ R) :
    (P 0 0 * P 1 1 - P 1 0 * P 0 1) * (P 2 0 * P 3 3 - P 3 0 * P 2 3) -
    (P 0 0 * P 1 3 - P 1 0 * P 0 3) * (P 2 0 * P 3 1 - P 3 0 * P 2 1) =
    μ * peterssonQuadric P :=
  prop_4_2_complementary_minor_proved μ P hP

/-- **Pure Mathlib Critical Integer Characterization (Theorem 4.3; lines 323--329).**
For any even $\kappa \ge 4$ and integer $s \in \mathbb{Z}$, both Böcherer gamma factors $G(s)$
and $G(1 - s)$ are regular at $s$ if and only if either $2 \le s \le \kappa - 2$ is even or
$3 - \kappa \le s \le -1$ is odd. -/
theorem critical_std_char (κ : ℕ) (hκ : 4 ≤ κ) (hκ_even : Even κ) (s : ℤ) :
    (stdGammaRegular κ s ∧ stdGammaRegular κ (1 - s)) ↔ IsCriticalStd κ s :=
  critical_std_char_proved κ hκ hκ_even s

/-- **Pure Mathlib Darboux Specialization & Multi-Form Monomial Algebraic Independence (Theorem 4.3 / Theorem 2(2); lines 331--337).**
1. For any field $K$ and $s, x, y, z, h \in K$ with $x \neq 0, y \neq 0$, the Darboux matrix
   `darbouxSpecMatrix s x y z h w` satisfies $P^\top J P = s^w J$, has determinant $s^{2w}$
   (invertible whenever $s \neq 0$), and has $\det A = x y$, $\det C = z h$, and $q = x z$;
2. For EVERY $r \ge 1$ and ANY field $K$, the $3r + 1$ monomials
   $s$ and $(x_i y_i,\; z_i h_i,\; x_i z_i)_{i=1}^r$ in $K[s, (x_i, y_i, z_i, h_i)_{i=1}^r]$
   are algebraically independent (`AlgebraicIndependent K`) over $K$. -/
theorem darboux_monomials_algebraicIndependent
    (K : Type*) [Field K] (r : ℕ) :
    (∀ (s x y z h : K) (w : ℕ), x ≠ 0 → y ≠ 0 →
      IsGSp4 (darbouxSpecMatrix s x y z h w) (s ^ w) ∧
      (darbouxSpecMatrix s x y z h w).det = s ^ (2 * w) ∧
      (s ≠ 0 → (darbouxSpecMatrix s x y z h w).det ≠ 0) ∧
      (blockA (darbouxSpecMatrix s x y z h w)).det = x * y ∧
      (blockC (darbouxSpecMatrix s x y z h w)).det = z * h ∧
      peterssonQuadric (darbouxSpecMatrix s x y z h w) = x * z) ∧
    AlgebraicIndependent K
      (fun idx : Option (Fin r × Fin 3) =>
        match idx with
        | none => (MvPolynomial.X (none : Option (Fin r × Fin 4)) :
            MvPolynomial (Option (Fin r × Fin 4)) K)
        | some (i, 0) =>
            MvPolynomial.X (some (i, 0)) * MvPolynomial.X (some (i, 1))
        | some (i, 1) =>
            MvPolynomial.X (some (i, 2)) * MvPolynomial.X (some (i, 3))
        | some (i, 2) =>
            MvPolynomial.X (some (i, 0)) * MvPolynomial.X (some (i, 2))) :=
  darboux_monomials_algebraicIndependent_proved K r

/-- **Theorem 2 / Theorem 4.3 (Motivic Deligne & Degree-5 Standard $L$-Value Period Relations; §1.3, §4.2, lines 45--50, 306--338).**
Derives all Deligne and degree-$5$ standard $L$-value proportionality relations from
`SiegelStdLInput` and `prop_4_2_complementary_minor`:
$c^+(W) \sim c^-(W) \sim t^{-w} q$, positive (untwisted and even-character twisted) critical
values $L_{\mathrm{std}}(F, m) \sim t^{3m} c^+(W) \sim t^{3m - w} q$, and untwisted negative
critical values $L_{\mathrm{std}}(F, 1 - m) \sim t^{2(1-m)} c^-(W) \sim t^{2(1-m) - w} q$.
(Four-way algebraic independence on the Darboux coordinate model is proved separately in
`darboux_monomials_algebraicIndependent`.) -/
theorem thm_2_darboux_and_std_L
    {C : Type*} [Field C] {k : Subfield C}
    (inp : SiegelStdLInput C k) :
    let w : ℕ := 2 * inp.κ - 3
    AlgProportional k inp.cPlusW (inp.t ^ (-(w : ℤ)) * peterssonQuadric inp.P) ∧
    AlgProportional k inp.cMinusW (inp.t ^ (-(w : ℤ)) * peterssonQuadric inp.P) ∧
    (∀ m : ℕ, IsCriticalStdPos inp.κ (m : ℤ) →
      AlgProportional k (inp.L_std (m : ℤ)) (inp.t ^ (3 * (m : ℤ)) * inp.cPlusW) ∧
      AlgProportional k (inp.L_std (m : ℤ)) (inp.t ^ (3 * (m : ℤ) - (w : ℤ)) * peterssonQuadric inp.P) ∧
      AlgProportional k (inp.L_std_tw m) (inp.t ^ (3 * (m : ℤ) - (w : ℤ)) * peterssonQuadric inp.P) ∧
      AlgProportional k (inp.L_std (1 - (m : ℤ))) (inp.t ^ (2 * (1 - (m : ℤ))) * inp.cMinusW) ∧
      AlgProportional k (inp.L_std (1 - (m : ℤ)))
        (inp.t ^ (2 * (1 - (m : ℤ)) - (w : ℤ)) * peterssonQuadric inp.P)) :=
  thm_2_darboux_and_std_L_proved inp

/-- **Pure Mathlib Quadric Irreducibility, Substitution Injectivity, and UFD No-$h$-th-Root Theorem (§5.2, lines 395, 408, 428).**
Over any field $K$:
1. The rank-$4$ Petersson quadric $X_0 X_2 + X_1 X_3 \in K[X_0, X_1, X_2, X_3]$ is irreducible;
2. The quadric substitution $K[s, q] \to K[s, X_0, X_1, X_2, X_3]$ sending $s \mapsto s$,
   $q \mapsto X_0 X_2 + X_1 X_3$ is injective;
3. *(No $h$-th roots in $\operatorname{Frac}(K[t, q])$):* For every $h \ge 2$, $\lambda \in K^\times$,
   and $b \in \mathbb{Z}$, no fraction $P / Q$ ($Q \neq 0$) in $\operatorname{Frac}(K[t, q])$
   has $h$-th power equal to $\lambda \cdot t^b \cdot q$. -/
theorem quadric_irreducible_and_no_hth_root
    (K : Type*) [Field K] :
    Irreducible (MvPolynomial.X (0 : Fin 4) * MvPolynomial.X 2 +
                 MvPolynomial.X 1 * MvPolynomial.X 3 : MvPolynomial (Fin 4) K) ∧
    Function.Injective
      (MvPolynomial.aeval (R := K)
        (fun i : Fin 2 =>
          match i with
          | 0 => (MvPolynomial.X (0 : Fin 5) : MvPolynomial (Fin 5) K)
          | 1 => MvPolynomial.X 1 * MvPolynomial.X 3 + MvPolynomial.X 2 * MvPolynomial.X 4)) ∧
    (∀ (h : ℕ), 2 ≤ h →
      ∀ (lam : K), lam ≠ 0 →
      ∀ (b : ℤ) (P Q : MvPolynomial (Fin 2) K), Q ≠ 0 →
        let tPoly : MvPolynomial (Fin 2) K := MvPolynomial.X 0
        let qPoly : MvPolynomial (Fin 2) K := MvPolynomial.X 1
        ¬ (if 0 ≤ b then
            P ^ h = MvPolynomial.C lam * tPoly ^ b.toNat * qPoly * Q ^ h
           else
            P ^ h * tPoly ^ (-b).toNat = MvPolynomial.C lam * qPoly * Q ^ h)) :=
  quadric_irreducible_and_no_hth_root_proved K

/-- **Lemmas 5.1 & 5.2 (Stratum Hodge--Tate Interval & Translation-Test Arithmetic; §5.1, lines 351--373).**
1. Every Gysin stratum $H^{n-r-h}(\overline{D}_I \cap B_J)(-h)$ ($r + h \le n$) has Hodge--Tate
   interval $[h, n - r] \subseteq [0, n]$;
2. The translation-test condition $[b, b + d] \subseteq [0, m - 1]$ is equivalent to
   $0 \le b \wedge 1 + b + d \le m$. -/
theorem lem_5_1_and_5_2_translation_weights
    (n r h : ℕ) (hrh : r + h ≤ n) (d m : ℕ) (b : ℤ) :
    (h ≤ n - r ∧ n - r ≤ n) ∧
    ((0 ≤ b ∧ b + (d : ℤ) ≤ (m : ℤ) - 1) ↔ (0 ≤ b ∧ (1 : ℤ) + b + (d : ℤ) ≤ (m : ℤ))) :=
  lem_5_1_and_5_2_translation_weights_proved n r h hrh d m b

/-- **Theorem 5.3 (Weighted Degree Additivity & Quadric Monomial Effectiveness / Exact Wan Degree; §5.2, lines 379--416).**
Proves weighted monomial cost additivity AND derives from the split upper/lower bounds
(`WanBoundsModel`: Lemma 5.1 upper realization + Lemma 5.2 lower translation test) the exact
monomial effectiveness criterion `W.isEffective (t ^ b * q) ↔ 0 ≤ b` and exact Wan degree
`W.wanDeg (t ^ (b : ℤ) * q) = 1 + b + 2 * w` for every $b \in \mathbb{N}$.
(Full ring-intersection equalities inside $K^{\mathrm{alg}}$ are outside this monomial core.) -/
theorem thm_5_3_weighted_degree_rings
    {ι : Type*} [Fintype ι] (cost : ι → ℕ)
    (b₁ b₂ : ℕ) (e₁ e₂ : ι → ℕ)
    {C : Type*} [Field C] {k : Subfield C} {t q : C} {w : ℕ}
    (W : WanBoundsModel C k t q w) :
    weightedMonomialCost cost (b₁ + b₂) (e₁ + e₂) =
      weightedMonomialCost cost b₁ e₁ + weightedMonomialCost cost b₂ e₂ ∧
    (∀ b : ℤ, W.isExtended (t ^ b * q)) ∧
    (∀ b : ℤ, W.isEffective (t ^ b * q) ↔ 0 ≤ b) ∧
    (∀ b : ℕ, W.wanDeg (t ^ (b : ℤ) * q) = ((1 + b + 2 * w : ℕ) : WithTop ℕ)) :=
  thm_5_3_weighted_degree_rings_proved cost b₁ b₂ e₁ e₂ W

/-- **Theorem 3 / Corollary 5.4 (Exact Degree-5 Standard $L$-Value Effectiveness Phase Transition & Kurokawa $\Upsilon_{20}$; §1.3, §5.2, lines 56--61, 420--431).**
Derives from `SiegelStdLInput`, `WanBoundsModel` (split Lemma 5.1/5.2 bounds), and
`prop_4_2_complementary_minor`:
1. Parity exclusion: $3m \neq 2\kappa - 3$ for every even $m$;
2. Sharp phase transition for every even $2 \le m \le \kappa - 2$ (untwisted and even-character twisted):
   - $3m < 2\kappa - 3 \implies L_{\mathrm{std}}(F, m) \notin \mathcal{P}$ (`wanDeg = ⊤`), while $\in \mathcal{P}[1/\pi]$;
   - $3m > 2\kappa - 3 \implies L_{\mathrm{std}}(F, m) \in \mathcal{P}$ with exact Wan degree $2\kappa - 2 + 3m$;
3. Every untwisted negative critical value $L_{\mathrm{std}}(F, 1 - m)$, $I$, $N$, and $c^\pm(W)$
   lies in $\mathcal{P}[1/\pi] \setminus \mathcal{P}$, whereas $q \in \mathcal{P}$ has exact Wan degree $4\kappa - 5$;
4. For Kurokawa's $\Upsilon_{20}$ ($\kappa = 20, w = 37$): $m \in \{2, 4, 6, 8, 10, 12\}$ are non-periods,
   while $m = 14, 16, 18$ are effective periods of exact Wan degrees $80, 86, 92$. -/
theorem thm_3_std_L_effectiveness
    {C : Type*} [Field C] {k : Subfield C}
    (inp : SiegelStdLInput C k)
    (W : WanBoundsModel C k inp.t (peterssonQuadric inp.P) (2 * inp.κ - 3)) :
    let w : ℕ := 2 * inp.κ - 3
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
      (W.isEffective (inp.L_std 18) ∧ W.wanDeg (inp.L_std 18) = (92 : WithTop ℕ))) :=
  thm_3_std_L_effectiveness_proved inp W

/-! ### Section 6: Hilbert Modular Forms, Yoshida's Period Conjecture, and All-Degree Asai Motives -/

/-- **Pure Mathlib $\mathfrak{sl}_2$ Dimension & Hilbert Hodge--Tate Obstruction (Proposition 6.1; lines 446--462).**
1. Over any field $K$, $\dim_K \mathfrak{sl}_2(K) = 3$;
2. For any cohomological Hilbert weight $\mathbf{k} = (k_\tau)$ ($k_\tau \ge 2$ of uniform parity):
   $k_0 - k_\tau$ and $k_0 + k_\tau - 2$ are even, $2 \cdot \mathrm{htLow}(\tau) < w < 2 \cdot \mathrm{htHigh}(\tau)$,
   and $\mathrm{htLow}(\tau) < \mathrm{htHigh}(\tau)$ (strictly distinct, neither equals $w/2$). -/
theorem sl2_finrank_and_hilbert_ht
    (K : Type*) [Field K] {d : ℕ} (wt : HilbertWeight d) :
    Module.finrank K (sl2LieSubmodule K) = 3 ∧
    (∀ τ : Fin d,
      Even (wt.k₀ - wt.k τ) ∧
      Even (wt.k₀ + wt.k τ - 2) ∧
      2 * wt.htLow τ < wt.w ∧
      wt.w < 2 * wt.htHigh τ ∧
      wt.htLow τ < wt.htHigh τ) :=
  sl2_finrank_and_hilbert_ht_proved K wt

/-- **Proposition 6.1, Lemma 6.2, and Theorem 6.3 (Multi-Form Hilbert Monodromy Dimension Core; §6.1, lines 456--489).**
Combining `HilbertAsaiInput` with `sl2_finrank` gives $\dim G_\ell^\circ = 1 + 3 R_{\mathrm{Hilb}}$
for every prime $\ell \ge 2$. -/
theorem prop_6_1_lem_6_2_thm_6_3_hilbert_monodromy
    {d : ℕ} (inp : HilbertAsaiInput d) :
    ∀ ℓ : ℕ, Nat.Prime ℓ → inp.monodromyDim ℓ = 1 + 3 * inp.R_hilb :=
  prop_6_1_lem_6_2_thm_6_3_hilbert_monodromy_proved inp

/-- **Theorem 6.4 & Corollary 6.5 (Hilbert MT/GPC Dimensional Core under Hypothesis (SC); §6.2, lines 512--542).**
From `HilbertAsaiInput` (with Nori upper bound `noriDim ≤ 1 + 3 R_hilb`), `sl2_finrank`, and
`prop_2_4_f0_normality`, derives exact dimension equality `trdeg = noriDim = mtDim = 1 + 3 R_hilb`
(and `1 + 3 d` when `R_hilb = d`). (Scheme-level group equality and period-field independence are
outside this dimensional core.) -/
theorem thm_6_4_cor_6_5_hilbert_mt_gpc
    {d : ℕ} (inp : HilbertAsaiInput d)
    (h_upper : inp.noriDim ≤ 1 + 3 * inp.R_hilb) :
    1 + 3 * inp.R_hilb ≤ inp.trdeg ∧
    inp.trdeg = 1 + 3 * inp.R_hilb ∧
    inp.noriDim = 1 + 3 * inp.R_hilb ∧
    inp.mtDim = 1 + 3 * inp.R_hilb ∧
    (inp.R_hilb = d → inp.trdeg = 1 + 3 * d) :=
  thm_6_4_cor_6_5_hilbert_mt_gpc_proved inp h_upper

/-- **Pure Mathlib $\mathrm{Spin}_4 \twoheadrightarrow \mathrm{SO}_4$ Exact Kernel, $\dim \mathfrak{so}_4 = 6$, and Asai Subset-Sum Extrema (Theorem 6.6; lines 558, 579).**
Over any field $K$ with $\operatorname{char} K \neq 2$:
1. `kronecker2x2` is multiplicative and satisfies
   $(A \otimes B)^\top S (A \otimes B) = (\det A \det B) S$ (landing in $\mathrm{SO}_4(K, S)$ for $A, B \in \mathrm{SL}_2$);
2. The kernel on $\mathrm{SL}_2(K) \times \mathrm{SL}_2(K)$ is **exactly** $\{(I_2, I_2), (-I_2, -I_2)\}$;
3. $\dim_K \mathfrak{so}_4(K, S) = 6 = 2 \cdot \dim_K \mathfrak{sl}_2(K)$;
4. For $k_1 \equiv k_2 \pmod 2$ ($k_1, k_2 \ge 2$), the Poincaré duality parity sign
   $(-1)^2 \cdot (-1)^{k_1 - 2} (-1)^{k_2 - 2} = +1$;
5. On any Hilbert weight $\mathbf{k}$, the Asai subset-sum Hodge--Tate index $\sum_{\tau \in S} (k_\tau - 1)$
   lies in $[0, W_{\mathrm{As}}]$, attaining $0$ uniquely at $S = \emptyset$ and $W_{\mathrm{As}}$ uniquely at $S = \mathrm{univ}$. -/
theorem spin4_to_so4_exact_kernel_and_dim
    (K : Type*) [Field K] (hchar : (2 : K) ≠ 0)
    {d : ℕ} (wt : HilbertWeight d) :
    (∀ A₁ A₂ B₁ B₂ : Matrix (Fin 2) (Fin 2) K,
      kronecker2x2 (A₁ * A₂) (B₁ * B₂) = kronecker2x2 A₁ B₁ * kronecker2x2 A₂ B₂) ∧
    (∀ A B : Matrix (Fin 2) (Fin 2) K,
      (kronecker2x2 A B).transpose * so4FormS K * kronecker2x2 A B = (A.det * B.det) • so4FormS K) ∧
    (∀ A B : Matrix (Fin 2) (Fin 2) K, A.det = 1 → B.det = 1 →
      (kronecker2x2 A B = 1 ↔ (A = 1 ∧ B = 1) ∨ (A = -1 ∧ B = -1))) ∧
    Module.finrank K (so4LieSubmodule K) = 6 ∧
    (∀ k₁ k₂ : ℕ, 2 ≤ k₁ → 2 ≤ k₂ → k₁ % 2 = k₂ % 2 →
      ((-1 : ℤ) ^ 2) * ((-1 : ℤ) ^ (k₁ - 2)) * ((-1 : ℤ) ^ (k₂ - 2)) = 1) ∧
    (∀ S : Finset (Fin d),
      wt.asaiSubsetHT S ≤ wt.W_As ∧
      (wt.asaiSubsetHT S = 0 ↔ S = ∅) ∧
      (wt.asaiSubsetHT S = wt.W_As ↔ S = Finset.univ)) :=
  spin4_to_so4_exact_kernel_and_dim_proved K hchar wt

/-- **Theorem 6.6 (All-Degree Asai Monodromy & Real-Quadratic Dimensional Core; §6.3, lines 560--579).**
From `HilbertAsaiInput`, `sl2_finrank`, `so4_finrank`, and `prop_2_4_f0_normality`:
1. For arbitrary degree $d \ge 2$, $\dim G_\ell^\circ(\operatorname{As}_{\mathbb{Q}}(f)) = 1 + 3 r_{\mathrm{As}}(f) \le \operatorname{trdeg}$;
2. For $d = 2$ without conjugate twists ($R_{\mathrm{hilb}} = 2 [E_f : \mathbb{Q}]$) and orthogonal
   upper bound `noriDim ≤ 1 + [E_f : ℚ] * dim so_4`, exact dimensional equality holds at
   $1 + 6 [E_f : \mathbb{Q}]$, giving $7$ when $[E_f : \mathbb{Q}] = 1$. -/
theorem thm_6_6_asai_real_quadratic
    {d : ℕ} (inp : HilbertAsaiInput d) :
    (∀ ℓ : ℕ, Nat.Prime ℓ → inp.monodromyDim ℓ = 1 + 3 * inp.R_hilb) ∧
    1 + 3 * inp.R_hilb ≤ inp.trdeg ∧
    (d = 2 → inp.R_hilb = 2 * inp.fixedDeg →
      inp.noriDim ≤ 1 + inp.fixedDeg * Module.finrank ℚ (so4LieSubmodule ℚ) →
      inp.trdeg = 1 + 6 * inp.fixedDeg ∧
      inp.noriDim = 1 + 6 * inp.fixedDeg ∧
      inp.mtDim = 1 + 6 * inp.fixedDeg ∧
      (inp.fixedDeg = 1 → inp.trdeg = 7)) :=
  thm_6_6_asai_real_quadratic_proved inp

/-- **Pure Mathlib $\mathbb{F}_2$-Affine Basis Odd-Determinant & Lattice Theorem (Theorem 6.7(3); line 618).**
For EVERY $d \ge 1$ and EVERY $\mathbb{F}_2$-affine basis $\varepsilon : \mathrm{Fin}(d+1) \to (\mathrm{Fin}\ d \to \mathbb{F}_2)$:
1. Translating all signatures by any fixed $\delta : \mathrm{Fin}\ d \to \mathbb{F}_2$ preserves `IsF2AffineBasis`;
2. The $(d + 1) \times (d + 1)$ integer exponent matrix `affineExponentMatrix ε` has **odd determinant**:
   `((affineExponentMatrix ε).det : ZMod 2) = 1` (hence `(affineExponentMatrix ε).det ≠ 0`);
3. Every vector $v \in \mathbb{Z}^{d+1}$ multiplied by `det` lies in the $\mathbb{Z}$-span of the
   $d + 1$ rows (finite-index sublattice). -/
theorem affine_basis_matrix_det_odd
    {d : ℕ} (ε : Fin (d + 1) → (Fin d → ZMod 2))
    (hε : IsF2AffineBasis ε) :
    (∀ δ : Fin d → ZMod 2, IsF2AffineBasis (fun j => δ + ε j)) ∧
    ((affineExponentMatrix ε).det : ZMod 2) = 1 ∧
    (affineExponentMatrix ε).det ≠ 0 ∧
    (∀ v : Fin (d + 1) → ℤ,
      ∃ coeffs : Fin (d + 1) → ℤ,
        ∀ col : Fin (d + 1),
          (affineExponentMatrix ε).det * v col =
            ∑ row : Fin (d + 1), coeffs row * affineExponentMatrix ε row col) :=
  affine_basis_matrix_det_odd_proved ε hε

/-- **Pure Mathlib Segre $2 \times 2$ Flattening & Partial-Conjugate Basis Theorem (Theorem 6.8; lines 627--641).**
For any $d \ge 1$ and field $K$ with $\operatorname{char} K \neq 2$:
1. Every pure tensor $v \in (\mathrm{Fin}\ d \to \mathrm{Bool}) \to K$ annihilates EVERY $2 \times 2$
   flattening minor `flatteningMinor v S η₁ η₂ ξ₁ ξ₂ = 0`;
2. Coordinate rescaling commutes with every partial complex conjugation $F_\tau$;
3. For each $\tau$, if $c_+, c_- \neq 0$, the vectors $(c_+, c_-)$ and $(c_+, -c_-)$ have determinant
   $-2 c_+ c_- \neq 0$, hence form a basis of $K^2$;
4. On $V = (\mathbb{C}^2)^{\otimes d}$ of dimension $n = 2^d$ with parallel weight $\kappa \ge 4$
   and $W = d(\kappa - 1)$, $2 \cdot \sum_{S \subseteq \mathrm{Fin}\ d} (\kappa - 1) |S| = 2^d \cdot d(\kappa - 1)$. -/
theorem segre_flattening_and_partial_conj_basis
    (K : Type*) [Field K] (hchar : (2 : K) ≠ 0) (d : ℕ) :
    (∀ v : (Fin d → Bool) → K, IsPureTensor v →
      ∀ (S : Finset (Fin d)) (η₁ η₂ ξ₁ ξ₂ : Fin d → Bool),
        flatteningMinor v S η₁ η₂ ξ₁ ξ₂ = 0) ∧
    (∀ (τ : Fin d) (lam v : (Fin d → Bool) → K),
      partialConj τ (fun η => lam η * v η) = fun η => lam η * partialConj τ v η) ∧
    (∀ c_p c_m : K, c_p ≠ 0 → c_m ≠ 0 →
      (!![c_p, c_p; c_m, -c_m] : Matrix (Fin 2) (Fin 2) K).det = -2 * c_p * c_m ∧
      (!![c_p, c_p; c_m, -c_m] : Matrix (Fin 2) (Fin 2) K).det ≠ 0) ∧
    (∀ κ : ℕ, 2 * ∑ S : Finset (Fin d), (κ - 1) * S.card = 2 ^ d * (d * (κ - 1))) :=
  segre_flattening_and_partial_conj_basis_proved K hchar d

/-- **Theorem 4 / Theorems 6.7--6.8 (Hilbert Critical $L$-Value Effectiveness Threshold & All-Degree Dyadic Asai MT Core; §1.3, §6.3, lines 68--71, 583--641).**
From the split upper/lower Wan bounds in `SignedShimuraInput` and the reductive ideal data in
`HilbertAsaiInput` (`R_hilb = d`), derives:
1. Exact critical Hilbert $L$-value relation $L(f \otimes \chi, m) \sim t^{d(m - \kappa + 1)} \alpha_{\delta + \varepsilon}$
   whenever $L(f \otimes \chi, m) \neq 0$ ($1 \le m \le \kappa - 1$);
2. Sharp effectiveness threshold: $L(f \otimes \chi, m) \notin \mathcal{P}$ for every nonzero
   critical value with $1 \le m \le \kappa - 2$, whereas at the top critical point $m = \kappa - 1$
   nonvanishing is automatic, $L(f \otimes \chi, \kappa - 1) \in \mathcal{P}$, and its exact Wan
   volume degree equals $1 + d(\kappa - 1)$;
3. All-degree Asai monodromy and Mumford--Tate dimension equality:
   $\dim G_\ell^\circ(\operatorname{As}_{\mathbb{Q}}(f)) = \dim \operatorname{MT}(\operatorname{As}_{\mathbb{Q}}(f)) = 1 + 3d$
   for every prime $\ell \ge 2$ (via `sl2_finrank` and `prop_2_4_f0_normality`). -/
theorem thm_4_hilbert_L_effectiveness
    {d : ℕ} {C : Type*} [Field C] {k : Subfield C}
    (sh : SignedShimuraInput d C k)
    (asai : HilbertAsaiInput d)
    (hR_d : asai.R_hilb = d) :
    (∀ (ε : Fin d → ZMod 2) (m : ℕ), 1 ≤ m → m ≤ sh.κ - 1 → sh.L_hilb ε m ≠ 0 →
      AlgProportional k (sh.L_hilb ε m)
        (sh.t ^ ((d : ℤ) * ((m : ℤ) - (sh.κ : ℤ) + 1)) * sh.alpha (sh.delta + ε)) ∧
      (m ≤ sh.κ - 2 → ¬ sh.isEffective (sh.L_hilb ε m))) ∧
    (∀ ε : Fin d → ZMod 2,
      sh.L_hilb ε (sh.κ - 1) ≠ 0 ∧
      sh.isEffective (sh.L_hilb ε (sh.κ - 1)) ∧
      sh.wanDeg (sh.L_hilb ε (sh.κ - 1)) = ((1 + d * (sh.κ - 1) : ℕ) : WithTop ℕ)) ∧
    (∀ ℓ : ℕ, Nat.Prime ℓ → asai.monodromyDim ℓ = 1 + 3 * d) ∧
    asai.mtDim = 1 + 3 * d :=
  thm_4_hilbert_L_effectiveness_proved sh asai hR_d

/-! ### Section 7: Grand Higher-Rank Automorphic Disjointness and Relative Mixed Nori Inequality -/

/-- **Pure Mathlib Lie-Type, Adjoint Sen-Weight, and $G_{\mathbb{Q}}$-Transitivity Separation (Lemma 7.1 & Theorem 7.2; §7.1, lines 651--706).**
1. *(Lie-type separation):* $\dim_{\mathbb{Q}} \mathfrak{sp}_4(\mathbb{Q}) = 10 \neq 3 = \dim_{\mathbb{Q}} \mathfrak{sl}_2(\mathbb{Q})$;
2. *(Siegel adjoint Sen-weight separation):* Every Siegel factor of weight $w \ge w_{\min} \ge 3$
   is `AdjointWeightSeparated` from every abelian factor ($\max \le 1$), every $\mathfrak{sl}_2$
   factor, and every $H^{\le w_{\min} - 1}(X, D)$ factor ($\max \le w_{\min} - 1$);
3. *(Hilbert adjoint Sen-weight separation):* Every Hilbert/Asai $\mathfrak{sl}_2$-factor with $k_\tau \ge 3$
   ($\max = k_\tau - 1 \ge 2$) is `AdjointWeightSeparated` from every Siegel $\mathfrak{sp}_4$-factor
   and every abelian factor ($\max \le 1$);
4. *($G_{\mathbb{Q}}$-transitivity exclusion, Lemma 7.1(2b)):* Under a transitive $G$-action on $\Sigma$,
   if `f` is $G$-equivariant and `c` is $G$-fixed, then `eqv (f τ₁) c` forces `eqv (f τ₁) (f τ₂)`
   for every $\tau_2 \in \Sigma$. -/
theorem lie_type_and_adjoint_weight_separation :
    (Module.finrank ℚ (sp4LieSubmodule ℚ) ≠ Module.finrank ℚ (sl2LieSubmodule ℚ)) ∧
    (∀ (w w_min : ℕ), 3 ≤ w_min → w_min ≤ w →
      (∀ q : SimpleFactorProfile, q.maxAdjWeight ≤ 1 →
        AdjointWeightSeparated ⟨.sp4, w⟩ q) ∧
      (∀ w_h : ℕ, AdjointWeightSeparated ⟨.sp4, w⟩ ⟨.sl2, w_h⟩) ∧
      (∀ q : SimpleFactorProfile, q.maxAdjWeight ≤ w_min - 1 →
        AdjointWeightSeparated ⟨.sp4, w⟩ q)) ∧
    (∀ (k_τ : ℕ), 3 ≤ k_τ →
      (∀ w_s : ℕ, AdjointWeightSeparated ⟨.sl2, k_τ - 1⟩ ⟨.sp4, w_s⟩) ∧
      (∀ q : SimpleFactorProfile, q.maxAdjWeight ≤ 1 →
        AdjointWeightSeparated ⟨.sl2, k_τ - 1⟩ q)) ∧
    (∀ {G S X : Type*} [Group G] [MulAction G S] [MulAction G X]
      (eqv : X → X → Prop),
      Equivalence eqv →
      (∀ (g : G) (x y : X), eqv x y → eqv (g • x) (g • y)) →
      ∀ (f : S → X), (∀ (g : G) (τ : S), g • f τ = f (g • τ)) →
      ∀ (c : X), (∀ (g : G), g • c = c) →
      (∀ τ₁ τ₂ : S, ∃ g : G, g • τ₁ = τ₂) →
      ∀ τ₁ τ₂ : S, eqv (f τ₁) c → eqv (f τ₁) (f τ₂)) :=
  lie_type_and_adjoint_weight_separation_proved

/-- **Theorem 5 / Corollary 7.3 (Tower-Law Squeeze & Relative Mixed Nori Reduction; §1.3, §7.2, lines 73--76, 712--739).**
Partial/dimensional reduction of Corollary 7.3 / Theorem 5(2): from `RelativeNoriInput`, derives
1. $\operatorname{trdeg}_k k(P_{U_0}) = \dim G_k(U_0) = \dim S_{\mathrm{Siegel}} + \dim S_{\mathrm{Hilb}} + \dim S_{\mathrm{class}} + \dim G_k(U_{1\text{-mot}})$;
2. Tannakian subcategory tower-law squeeze: $\operatorname{trdeg}_k k(P_C) = \dim G_k(C)$ for
   every $C \in \langle U_0 \rangle^\otimes$;
3. Generalized Grothendieck--André inequality $\dim G_L(M) \le \operatorname{trdeg}_{\mathbb{Q}} L(P_M)$. -/
theorem thm_5_grand_disjointness_and_nori
    (nori : RelativeNoriInput) :
    nori.trdeg_U0 = nori.dimG_U0 ∧
    nori.dimG_U0 = nori.dimS_Siegel + nori.dimS_Hilb + nori.dimS_Class + nori.dimG_1mot ∧
    nori.trdeg_C = nori.dimG_C ∧
    nori.dimG_L_M ≤ nori.trdeg_L_M :=
  thm_5_grand_disjointness_and_nori_proved nori

/-- **Simultaneous Concrete Non-Vacuity Theorem (Paper §1.3).**
Every external input record in `SiegelHilbert118/Defs/Hypotheses.lean` is inhabited by an
explicitly constructed Mathlib witness (using `RatFunc ℚ` with constant subfield `ℚ` and
indeterminate `t = RatFunc.X` for the period-ring models, including simultaneous Kurokawa
`κ = 20, w = 37` witnesses for `SiegelStdLInput` and `WanBoundsModel`). -/
theorem nonvacuity_all_hypotheses :
    let kRat : Subfield (RatFunc ℚ) := (algebraMap ℚ (RatFunc ℚ)).fieldRange
    Nonempty SNCSuspensionInput ∧
    Nonempty InteriorCohomologyInput ∧
    Nonempty (F0OrbitInput (Multiplicative (ZMod 1)) Unit) ∧
    Nonempty (ReductiveIdealSystem 1) ∧
    Nonempty SiegelCollectionInput ∧
    (∃ inp : SiegelStdLInput (RatFunc ℚ) kRat,
      inp.κ = 20 ∧
      Nonempty (WanBoundsModel (RatFunc ℚ) kRat inp.t (peterssonQuadric inp.P) (2 * inp.κ - 3))) ∧
    Nonempty (HilbertAsaiInput 2) ∧
    Nonempty (SignedShimuraInput 2 (RatFunc ℚ) kRat) ∧
    Nonempty RelativeNoriInput :=
  nonvacuity_all_hypotheses_proved

end SiegelHilbert118
end
end
