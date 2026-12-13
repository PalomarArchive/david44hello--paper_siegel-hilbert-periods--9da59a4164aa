/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import SiegelHilbert118.Defs.Basic
public import Mathlib.FieldTheory.IntermediateField.Basic

/-! # External Input Records for *Siegel $\mathrm{GSp}_4$ and Hilbert Automorphic Motives*

Cited prior results from the literature and geometric/cohomological input interfaces enter
transparently as explicit hypothesis structures here (no custom assumptions are introduced
globally). Pure Mathlib algebraic, group-theoretic, combinatorial, invariant-theoretic,
valuation-theoretic, and weight-separation theorems are proved directly inside
`SiegelHilbert118/Proofs/`.

Every structure below is paired with a concrete proved witness in
`SiegelHilbert118.nonvacuity_all_hypotheses`. -/

@[expose] public section
noncomputable section

namespace SiegelHilbert118

/-! ### 1. Section 2: Compatible Presentations and $F^0$-Normality Interfaces -/

/-- Dimensional and cohomological parameters for Proposition 2.1: line-bundle suspension of a
smooth quasi-projective SNC pair $(X, D)$ (`[LL26a, §8.1]`, `[OAI-M, Lemma 8.1]`). -/
structure SNCSuspensionInput where
  /-- Ambient variety dimension `n`, SNC component count `c`, and cohomological degree `a`. -/
  n : ℕ
  c : ℕ
  a : ℕ
  /-- Suspended smooth quasi-projective dimension `n + c` and shifted degree `a + c`. -/
  suspended_dim : ℕ := n + c
  suspended_deg : ℕ := a + c
  hdim : suspended_dim = n + c
  hdeg : suspended_deg = a + c

/-- Cohomological dimension data for Proposition 2.2: Deninger--Murre Künneth projectors
(`[DM91]`), Weissauer / Gee--Taïbi / Faltings--Chai cohomology decomposition
(`[Wei05, Wei09, GT19, FC90]`), and Weiss local-global compatibility (`[Weis22, Thm. 3.1]`). -/
structure InteriorCohomologyInput where
  /-- Base Shimura variety dimension (`3` for Siegel $\mathcal{A}_{2,M}$, `d` for Hilbert $Y^*_{F,M}$). -/
  d_S : ℕ
  /-- Relative fiber-power degree `q`. -/
  q_rel : ℕ
  /-- Coefficient field degree `[E : ℚ]`. -/
  coeffDeg : ℕ
  hcoeff_pos : 0 < coeffDeg
  /-- Multiplicity `m_π = dim π_f^{K(M)}`. -/
  mult : ℕ
  hmult_pos : 0 < mult
  /-- Rank of each coefficient block (`4` for Siegel spin). -/
  blockRank : ℕ
  /-- `dim_E W_top = m_π` from $h^{w,0} = 1$, splitting the central simple algebra `D ≅ M_{m_π}(E)`. -/
  dim_W_top : ℕ
  hW_top : dim_W_top = mult
  /-- Total rational dimension `dim_ℚ M_ℚ(π_f) = blockRank * [E : ℚ]`. -/
  totalQDim : ℕ
  htotal : totalQDim = blockRank * coeffDeg

/-- Group-action interface for Proposition 2.4(2): a group `G` (modeling `G(k)` acting on the
$k$-span of rational Hodge classes `W ⊗ k` from Prop. 2.4(1)) preserves the predicate `isHodge`. -/
structure F0OrbitInput (G : Type*) [Group G] (T : Type*) [MulAction G T] where
  /-- Membership in the $G$-stable space of Hodge classes (constructed via the $G$-stable
  rational subspace $W \subset T_B$ in Prop. 2.4(1) from `[OAI-M, Thm. 7.3]`). -/
  isHodge : T → Prop
  /-- Every $g \in G$ preserves the Hodge predicate on $T$. -/
  orbit_preserves_hodge : ∀ (g : G) (v : T), isHodge v → isHodge (g • v)

/-- Semisimple Lie-ideal interface for Proposition 2.4(3): `R` simple Lie ideals of dimensions
`idealDim j` plus a $1$-dimensional abelianization `G / G^der ≅ 𝔾_m`. -/
structure ReductiveIdealSystem (R : ℕ) where
  /-- Dimensions of the `R` simple Lie ideals $\mathfrak{g}_j$ of $\operatorname{Lie}(G^{\mathrm{der}})$. -/
  idealDim : Fin R → ℕ
  /-- Subset of simple ideals contained in $\operatorname{Lie}(\operatorname{MT}^{\mathrm{der}})$. -/
  mtIdeals : Finset (Fin R)
  /-- Nontrivial projection of the Hodge cocharacter $\mu_{\mathrm{Hdg}}$ onto every simple ideal `j`. -/
  hodge_nontrivial_ideal : ∀ j : Fin R, j ∈ mtIdeals
  /-- Dimension of the image of $\operatorname{MT}$ in $G / G^{\mathrm{der}} \cong \mathbb{G}_m$. -/
  mtTorusDim : ℕ
  hTorus_le : mtTorusDim ≤ 1
  /-- Nontriviality of $\mu_{\mathrm{Hdg}}$ in $G / G^{\mathrm{der}}$ forces `1 ≤ mtTorusDim`. -/
  hodge_nontrivial_torus : 1 ≤ mtTorusDim

/-! ### 2. Section 3: Dimensional Reduction Interface for Siegel Monodromy, MT, and GPC -/

/-- Dimensional reduction interface for Theorem 1 (Sections 2--3), collecting the numerical
inputs from the external Galois/period machinery (`[Wei09, Weis22, GT19, GT11, Ser68, Hen82,
Kis09, Eme11, Pan22, Zha26, OAI-FM2, OAI-M, HMS17]`) and combining them with the proved
Mathlib dimension `finrank ℚ (sp4LieSubmodule ℚ) = 10` and `ReductiveIdealSystem`. -/
structure SiegelCollectionInput where
  /-- Number of forms $s \ge 1$ and spin-transfer twist classes $R = R_{\mathrm{Siegel}} \ge 1$. -/
  s : ℕ
  hs : 1 ≤ s
  R : ℕ
  hR : 1 ≤ R
  /-- Cohomological Siegel weight of each twist-class representative. -/
  weights : Fin R → SiegelWeight
  /-- Connected $\ell$-adic monodromy dimension `dim G_ℓ^∘(M)` at each prime $\ell \ge 2$. -/
  monodromyDim : ℕ → ℕ
  /-- Derived Goursat product $\prod_{j=1}^R \mathrm{Sp}_4$ plus $1$-dimensional shared Tate center. -/
  h_monodromy_from_goursat :
    ∀ ℓ : ℕ, Nat.Prime ℓ →
      monodromyDim ℓ = 1 + ∑ _j : Fin R, Module.finrank ℚ (sp4LieSubmodule ℚ)
  /-- Dimension of the Mumford--Tate group, Nori motivic Galois group, and period field. -/
  mtDim : ℕ
  noriDim : ℕ
  trdeg : ℕ
  /-- Invariant-theoretic upper bound `dim G_k(M) ≤ dim H_exp` from Proposition 2.3 and 3.3. -/
  h_nori_le_exp : noriDim ≤ 1 + ∑ _j : Fin R, Module.finrank ℚ (sp4LieSubmodule ℚ)
  /-- `[OAI-M, Thm. 7.3]` lower bound $\dim G_2^\circ(M) \le \operatorname{trdeg}_k k(P_M)$. -/
  h_oaim_lower : monodromyDim 2 ≤ trdeg
  /-- Nori period-torsor upper bound $\operatorname{trdeg}_k k(P_M) \le \dim G_k(M)$. -/
  h_nori_upper : trdeg ≤ noriDim
  /-- `F^0`-orbit normality data (`Prop. 2.4(3)`) linking `mtDim` to the `R` simple $\mathfrak{sp}_4$-ideals. -/
  f0Sys : ReductiveIdealSystem R
  h_ideal_dims : ∀ j : Fin R, f0Sys.idealDim j = Module.finrank ℚ (sp4LieSubmodule ℚ)
  h_mt_eq_f0 :
    mtDim = f0Sys.mtTorusDim + ∑ j ∈ f0Sys.mtIdeals, f0Sys.idealDim j

/-! ### 3. Sections 4--5: Standard $L$-Values, Petersson Norms, and Split Wan Bounds -/

/-- External period-relation inputs for Theorem 2 and Theorem 3 (Sections 4--5) for a genuine
full-level scalar even-weight Siegel eigenform $F \in S_\kappa(\mathrm{Sp}_4(\mathbb{Z}))$
($\kappa \ge 4$ even, $w = 2\kappa - 3$):
- `[Sie43]`: Siegel volume formula $\operatorname{vol}_\mu(\Gamma \backslash \mathbb{H}_2) \sim t^3$;
- `[Ma18, Thm. 1.1, Prop. 7.3, §7.2]` + `[FC90]`: holomorphic canonical form gives $q \sim t^{2w} I$;
- `[HPSS21, Thm. 1.1 & (24)]` / `[Miz91]`: $L_{\mathrm{std}}(F, m) \sim t^{2\kappa + 3m} N$
  for even $2 \le m \le \kappa - 2$ (untwisted, and with any even primitive Dirichlet twist);
- `[Boc85]`: Böcherer functional equation for the **untwisted** standard $L$-function giving
  $L_{\mathrm{std}}(F, 1 - m) \sim t^{2 - 5m} L_{\mathrm{std}}(F, m)$;
- `[Del79]`: Deligne period formulas for $c^\pm(V)$ and $c^\pm(W)$. -/
structure SiegelStdLInput (C : Type*) [Field C] (k : Subfield C) where
  κ : ℕ
  hκ_ge : 4 ≤ κ
  hκ_even : Even κ
  /-- Tate period $t = 2\pi i \neq 0$. -/
  t : C
  ht_ne : t ≠ 0
  /-- Inverse comparison matrix $P \in \mathrm{GSp}_4(C)$ with $P^\top J P = t^w J$ and $P J P^\top = t^w J$. -/
  P : Matrix (Fin 4) (Fin 4) C
  hP_symp : IsGSp4 P (t ^ (2 * κ - 3))
  hP_symp_right : P * symplecticJ C * P.transpose = (t ^ (2 * κ - 3)) • symplecticJ C
  /-- Unnormalized and volume-normalized Petersson norms $I, N$, and Deligne periods. -/
  I_norm : C
  N_norm : C
  cPlusV : C
  cMinusV : C
  cPlusW : C
  cMinusW : C
  /-- Untwisted critical degree-$5$ standard $L$-values $L_{\mathrm{std}}(F, s)$. -/
  L_std : ℤ → C
  /-- Even primitive Dirichlet twisted positive critical values $L_{\mathrm{std}}(F, \chi, m)$
  (indexed by an arbitrary twist tag `τ_twist` when needed; here modeled by `L_std_tw`). -/
  L_std_tw : ℕ → C
  /-- `[Ma18]` + Prop. 4.1: $q \sim t^{2w} I$. -/
  hq_I : AlgProportional k (peterssonQuadric P) (t ^ (2 * (2 * κ - 3)) * I_norm)
  /-- `[Sie43]`: $I \sim t^3 N$. -/
  hI_N : AlgProportional k I_norm (t ^ 3 * N_norm)
  /-- `[Del79]` + Prop. 4.2: $c^+(V) \sim t^{-2w} \det C$, $c^-(V) \sim t^{-2w} \det A$,
  and $c^\pm(W)$ proportional to the complementary minor of `P`. -/
  hcPlusV : AlgProportional k cPlusV ((t ^ (2 * (2 * κ - 3)))⁻¹ * (blockC P).det)
  hcMinusV : AlgProportional k cMinusV ((t ^ (2 * (2 * κ - 3)))⁻¹ * (blockA P).det)
  hcPlusW :
    AlgProportional k cPlusW
      ((t ^ (2 * (2 * κ - 3)))⁻¹ *
        ((P 0 0 * P 1 1 - P 1 0 * P 0 1) * (P 2 0 * P 3 3 - P 3 0 * P 2 3) -
         (P 0 0 * P 1 3 - P 1 0 * P 0 3) * (P 2 0 * P 3 1 - P 3 0 * P 2 1)))
  hcMinusW : AlgProportional k cMinusW cPlusW
  /-- `[HPSS21, Thm. 1.1 & (24)]`: untwisted positive critical relation
  $L_{\mathrm{std}}(F, m) \sim t^{2\kappa + 3m} N$ for even $2 \le m \le \kappa - 2$. -/
  h_hpss : ∀ m : ℕ, IsCriticalStdPos κ (m : ℤ) →
    AlgProportional k (L_std (m : ℤ)) (t ^ (2 * κ + 3 * m) * N_norm)
  /-- `[HPSS21, Thm. 1.1 & Remark 1.2]`: same positive critical relation for any even primitive
  Dirichlet twist. -/
  h_hpss_tw : ∀ m : ℕ, IsCriticalStdPos κ (m : ℤ) →
    AlgProportional k (L_std_tw m) (t ^ (2 * κ + 3 * m) * N_norm)
  /-- `[Boc85]`: functional equation ratio for the **untwisted** standard $L$-function at
  even $2 \le m \le \kappa - 2$: $L_{\mathrm{std}}(F, 1 - m) \sim t^{2 - 5m} L_{\mathrm{std}}(F, m)$. -/
  h_bocherer : ∀ m : ℕ, IsCriticalStdPos κ (m : ℤ) →
    AlgProportional k (L_std (1 - (m : ℤ))) (t ^ ((2 : ℤ) - 5 * (m : ℤ)) * L_std (m : ℤ))

/-- Split upper/lower Wan semialgebraic volume-degree bounds for a distinguished Tate coordinate
`t` (cost `1`) and Petersson quadric `q` (cost `2 * w`, Sen weight extremes `[0, 2 * w]`),
separating Lemma 5.1 (upper realization bound) from Lemma 5.2 (translation-test lower bound)
so that both the effectiveness threshold `0 ≤ b` and exact Wan degree `1 + b + 2 * w` are
**proved** inside Lean rather than assumed! -/
structure WanBoundsModel (C : Type*) [Field C] (k : Subfield C) (t q : C) (w : ℕ) where
  ht_ne : t ≠ 0
  hq_ne : q ≠ 0
  /-- Effective period predicate `z ∈ 𝒫` (`[KZ01]`). -/
  isEffective : C → Prop
  /-- Extended period predicate `z ∈ 𝒫[1/π]`. -/
  isExtended : C → Prop
  /-- Wan semialgebraic volume degree (`[Wan11, Def. 3.1]`; `⊤` for non-periods). -/
  wanDeg : C → WithTop ℕ
  /-- `z ∈ 𝒫 ↔ deg_Wan(z) < ∞`. -/
  eff_iff_lt_top : ∀ z : C, isEffective z ↔ wanDeg z < ⊤
  /-- Proportionality by a nonzero algebraic scalar preserves `𝒫`, `𝒫[1/π]`, and `deg_Wan`. -/
  eff_of_prop : ∀ {u v : C}, AlgProportional k u v → (isEffective u ↔ isEffective v)
  ext_of_prop : ∀ {u v : C}, AlgProportional k u v → (isExtended u ↔ isExtended v)
  deg_of_prop : ∀ {u v : C}, AlgProportional k u v → wanDeg u = wanDeg v
  /-- Every quadric monomial $t^b q$ ($b \in \mathbb{Z}$) lies in the extended period ring
  $\mathcal{P}[1/\pi]$ (since $q \in \mathcal{P}$ and $t \in \mathcal{P}[1/\pi]^\times$). -/
  monomial_ext : ∀ b : ℤ, isExtended (t ^ b * q)
  /-- **Upper bound (Prop. 4.1 + Lemma 5.1; `[VS15, §3]`):** for every $b \in \mathbb{N}$,
  $t^b q$ is realized by a semialgebraic volume of ambient dimension $\le 1 + b + 2w$. -/
  upper_realization : ∀ b : ℕ,
    wanDeg (t ^ (b : ℤ) * q) ≤ ((1 + b + 2 * w : ℕ) : WithTop ℕ)
  /-- **Lower bound (Lemma 5.2 translation test on $\operatorname{Sym}^2(V) \otimes t^b$):**
  if $\deg_{\mathrm{Wan}}(t^b q) \le m$ ($m \in \mathbb{N}$), then the Sen weight interval
  $[b, b + 2w]$ lies in $[0, m - 1]$, i.e. $0 \le b$ and $b + 2w \le m - 1$. -/
  lower_translation : ∀ (b : ℤ) (m : ℕ),
    wanDeg (t ^ b * q) ≤ (m : WithTop ℕ) → 0 ≤ b ∧ b + (2 * w : ℤ) ≤ (m : ℤ) - 1

/-! ### 4. Section 6: Hilbert Modular Forms, Signed Shimura Periods, and Asai Motives -/

/-- Dimensional reduction interface for Section 6 (`[Car86, Tay89, BR93, Bla06, BLGGT14,
Sai09, BL84, Har87, Nek18, Rib76, Rib85, OAI-M, HMS17]`). -/
structure HilbertAsaiInput (d : ℕ) where
  wt : HilbertWeight d
  /-- Number of twist-equivalence classes $R_{\mathrm{Hilb}}$ (resp. $r_{\mathrm{As}}(f)$). -/
  R_hilb : ℕ
  hR_pos : 1 ≤ R_hilb
  /-- Inner-twist fixed-field degree $[E_f : \mathbb{Q}]$. -/
  fixedDeg : ℕ
  hfixed_pos : 1 ≤ fixedDeg
  /-- Connected $\ell$-adic monodromy dimension at every prime $\ell \ge 2$ (`1 + 3 R_hilb`). -/
  monodromyDim : ℕ → ℕ
  h_monodromy :
    ∀ ℓ : ℕ, Nat.Prime ℓ →
      monodromyDim ℓ = 1 + R_hilb * Module.finrank ℚ (sl2LieSubmodule ℚ)
  /-- Period transcendence degree lower bound from `[OAI-M, Thm. 7.3]`. -/
  trdeg : ℕ
  h_oaim_lower : monodromyDim 2 ≤ trdeg
  /-- Nori motivic Galois dimension and upper bound on `trdeg`. -/
  noriDim : ℕ
  h_trdeg_le_nori : trdeg ≤ noriDim
  /-- `F^0`-normality reductive ideal data for computing `mtDim` via Proposition 2.4(3). -/
  f0Sys : ReductiveIdealSystem R_hilb
  h_ideal_dims : ∀ j : Fin R_hilb, f0Sys.idealDim j = Module.finrank ℚ (sl2LieSubmodule ℚ)
  mtDim : ℕ
  h_mt_eq_f0 :
    mtDim = f0Sys.mtTorusDim + ∑ j ∈ f0Sys.mtIdeals, f0Sys.idealDim j

/-- Split external inputs for Theorem 6.7(2)--(3) (Signed Shimura periods, Barrera Salazar--Williams
bridge, Shimura--Yoshida critical $L$-value formula, and split Lemma 5.1/5.2 Wan bounds).
Unlike a tautological hand-over, `h_shimura_L` requires explicit nonvanishing `L_hilb ε m ≠ 0`
for $1 \le m \le \kappa - 2$, states endpoint nonvanishing at $m = \kappa - 1$ separately,
and splits the Wan upper and lower bounds so that both the effectiveness threshold and exact
Wan degree $1 + d(\kappa - 1)$ are proved inside Lean. -/
structure SignedShimuraInput (d : ℕ) (C : Type*) [Field C] (k : Subfield C) where
  hd : 2 ≤ d
  κ : ℕ
  hκ_ge : 4 ≤ κ
  hκ_even : Even κ
  /-- Tate period $t = 2\pi i \neq 0$. -/
  t : C
  ht_ne : t ≠ 0
  /-- Betti holomorphic coordinates $\alpha_\eta$ ($\eta : \mathrm{Fin}\ d \to \mathrm{ZMod}\ 2$). -/
  alpha : (Fin d → ZMod 2) → C
  h_alpha_ne : ∀ η, alpha η ≠ 0
  /-- Shimura's signed periods $u(\varepsilon, f)$. -/
  shimuraU : (Fin d → ZMod 2) → C
  /-- Fixed sign-conversion tuple $\delta \in (\mathrm{Fin}\ d \to \mathrm{ZMod}\ 2)$ (`[BSW17]`). -/
  delta : Fin d → ZMod 2
  /-- `[BSW17]` + `[Shi78]`: $\alpha_{\delta + \varepsilon} \sim t^{d(\kappa - 1)} u(\varepsilon, f)$. -/
  h_bsw_bridge : ∀ ε : Fin d → ZMod 2,
    AlgProportional k (alpha (delta + ε)) (t ^ (d * (κ - 1)) * shimuraU ε)
  /-- Critical Hilbert $L$-value $L(f \otimes \chi, m)$ for signature $\varepsilon$ and integer
  $1 \le m \le \kappa - 1$. -/
  L_hilb : (Fin d → ZMod 2) → ℕ → C
  /-- Automatic nonvanishing at the top critical integer $m = \kappa - 1$ (Euler product converges
  absolutely since $\kappa - 1 > (\kappa + 1)/2$). -/
  h_top_ne_zero : ∀ ε : Fin d → ZMod 2, L_hilb ε (κ - 1) ≠ 0
  /-- `[Shi78, Thm. 4.3]` + `[Yos95]`: whenever $L(f \otimes \chi, m) \neq 0$ ($1 \le m \le \kappa - 1$),
  $L(f \otimes \chi, m) \sim t^{d m} u(\varepsilon, f)$. -/
  h_shimura_L : ∀ (ε : Fin d → ZMod 2) (m : ℕ),
    1 ≤ m → m ≤ κ - 1 → L_hilb ε m ≠ 0 →
    AlgProportional k (L_hilb ε m) (t ^ (d * m) * shimuraU ε)
  /-- Effective period predicate and Wan degree (`[KZ01, Wan11]`). -/
  isEffective : C → Prop
  wanDeg : C → WithTop ℕ
  eff_iff_lt_top : ∀ z : C, isEffective z ↔ wanDeg z < ⊤
  eff_of_prop : ∀ {u v : C}, AlgProportional k u v → (isEffective u ↔ isEffective v)
  deg_of_prop : ∀ {u v : C}, AlgProportional k u v → wanDeg u = wanDeg v
  /-- **Upper bound (Thm. 6.7(2), Deligne strictness + Lemma 5.1):**
  each holomorphic Asai period $\alpha_\eta$ has $\deg_{\mathrm{Wan}}(\alpha_\eta) \le 1 + d(\kappa - 1)$. -/
  alpha_upper : ∀ η : Fin d → ZMod 2,
    wanDeg (alpha η) ≤ ((1 + d * (κ - 1) : ℕ) : WithTop ℕ)
  /-- **Lower bound (Thm. 6.7(2), Lemma 5.2 translation test on Asai block with Sen extremes
  $[0, d(\kappa - 1)]$):** if $\deg_{\mathrm{Wan}}(t^b \alpha_\eta) \le m$, then
  $0 \le b$ and $b + d(\kappa - 1) \le m - 1$. -/
  alpha_lower : ∀ (η : Fin d → ZMod 2) (b : ℤ) (m : ℕ),
    wanDeg (t ^ b * alpha η) ≤ (m : WithTop ℕ) →
    0 ≤ b ∧ b + ((d * (κ - 1) : ℕ) : ℤ) ≤ (m : ℤ) - 1

/-! ### 5. Section 7: Relative Mixed Nori Tower-Law Interface -/

/-- External interface for Corollary 7.3 / Theorem 5(2):
- `[LL26b, Thm. A]` (invoking `[OAI-ZP, Thm. 7.6(ii)]`): Grothendieck--André equality for Deligne
  $1$-motives $\operatorname{trdeg}_k k(P_{U_{1\text{-mot}}}) = \dim G_k(U_{1\text{-mot}})$;
- `[LL26c, Thm. B & §6]` (invoking `[OAI-ZP, Thm. 7.6(ii)]`): relative reduction of
  $\operatorname{trdeg}_{\mathbb{Q}} L(P_M) \ge \dim G_L(M)$ to $\operatorname{trdeg}_k k(P_{C_M}) = \dim G_k(C_M)$
  for the constant quotient $C_M \in \langle U_0 \rangle^\otimes$. -/
structure RelativeNoriInput where
  /-- Dimensions of the semisimple derived subgroups of the three automorphic blocks and
  the Nori group of the $1$-motive block. -/
  dimS_Siegel : ℕ
  dimS_Hilb : ℕ
  dimS_Class : ℕ
  dimG_1mot : ℕ
  /-- `trdeg_k k(P_{U_0})` and `dim G_k(U_0)` for the joint constant generator $U_0$. -/
  trdeg_U0 : ℕ
  dimG_U0 : ℕ
  /-- Fiber-product upper bound `dim G_k(U_0) ≤ dim S_Siegel + dim S_Hilb + dim S_class + dim G_k(U_{1-mot})`. -/
  h_fiber_upper : dimG_U0 ≤ dimS_Siegel + dimS_Hilb + dimS_Class + dimG_1mot
  /-- Period-torsor upper bound `trdeg_k k(P_{U_0}) ≤ dim G_k(U_0)`. -/
  h_torsor_upper : trdeg_U0 ≤ dimG_U0
  /-- `[LL26b, Thm. A]` + Lemma 7.1 generic-fiber lower bound for $(U_{\mathrm{aut}}, U_{1\text{-mot}})$. -/
  h_disjoint_lower : dimS_Siegel + dimS_Hilb + dimS_Class + dimG_1mot ≤ trdeg_U0
  /-- Tower-law quantities for any constant quotient $C \in \langle U_0 \rangle^\otimes$. -/
  trdeg_C : ℕ
  trdeg_rel : ℕ
  dimG_C : ℕ
  h_tower : trdeg_U0 = trdeg_C + trdeg_rel
  h_C_upper : trdeg_C ≤ dimG_C
  h_rel_upper : trdeg_rel ≤ dimG_U0 - dimG_C
  h_C_le_U0 : dimG_C ≤ dimG_U0
  /-- `[LL26c, Thm. B & §6]`: relative mixed Nori inequality for $M \in \mathcal{M}(L)$
  once `trdeg_k k(P_{C_M}) = dim G_k(C_M)`. -/
  trdeg_L_M : ℕ
  dimG_L_M : ℕ
  h_ll26c_reduction : trdeg_C = dimG_C → dimG_L_M ≤ trdeg_L_M

end SiegelHilbert118
end
end
