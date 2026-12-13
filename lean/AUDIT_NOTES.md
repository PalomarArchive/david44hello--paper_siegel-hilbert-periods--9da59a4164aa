# Audit Notes and Exact Scope Disclosure

## 1. Attribution & Scope Boundary (Partial Formalization)

This formalization verifies **34 declarations** (`19` unconditional pure-Mathlib results —
`18` algebraic/group-theoretic/combinatorial theorems plus `1` simultaneous non-vacuity witness
theorem — and `15` conditional deductions from explicit input records). It is a **partial formalization** of
the paper's five Main Theorems:

- **Unconditional pure-Mathlib results (19 declarations, 8 Comparator targets):**
  Every algebraic, matrix, polynomial, finite-group, Lie-dimension, lattice-determinant, and
  weight-separation core proved directly in Mathlib `v4.35.0`:
  - `sp4_finrank`, `centralizer_double_transposition_d8`, `sym3_phi_embedding_rigidity`,
    `prop_4_2_complementary_minor`, `darboux_monomials_algebraicIndependent`,
    `quadric_irreducible_and_no_hth_root`, `spin4_to_so4_exact_kernel_and_dim`,
    `affine_basis_matrix_det_odd` (8 Comparator targets);
  - `prop_2_3_symplectic_pairing`, `even_lagrangian_obstruction`, `sl2_prod_no_alternating_form`,
    `inner_twist_orbit_count`, `prop_3_3_gl4_to_sp4_lift`, `critical_std_char`,
    `lem_5_1_and_5_2_translation_weights`, `sl2_finrank_and_hilbert_ht`,
    `segre_flattening_and_partial_conj_basis`, `lie_type_and_adjoint_weight_separation`,
    and `nonvacuity_all_hypotheses`.
- **Conditional effectiveness deductions (2 Comparator targets):**
  - `thm_3_std_L_effectiveness` derives the sharp phase transition ($3m < 2\kappa - 3 \implies \notin \mathcal{P}$
    vs. $3m > 2\kappa - 3 \implies \deg_{\mathrm{Wan}} = 2\kappa - 2 + 3m$), non-effectiveness of
    untwisted negative critical values / $I$ / $N$ / $c^\pm(W)$, exact $q$ degree $4\kappa - 5$,
    and Kurokawa $\Upsilon_{20}$ (six even indices $m \in \{2, 4, 6, 8, 10, 12\} \notin \mathcal{P}$;
    $m = 14, 16, 18 \mapsto 80, 86, 92$)
    from `SiegelStdLInput` (period relations `[Ma18, Sie43, Del79, HPSS21, Boc85]`, noting that
    `hq_I`, `hcPlusW`, and the functional-equation exponent also encapsulate paper-internal steps
    from §§4.1--4.2) and `WanBoundsModel` (split Lemma 5.1 upper realization and Lemma 5.2 lower
    translation bounds).
  - `thm_4_hilbert_L_effectiveness` derives the Hilbert critical $L$-value relation
    $L(f \otimes \chi, m) \sim t^{d(m - \kappa + 1)} \alpha_{\delta + \varepsilon}$ (guarded by
    explicit nonvanishing below $\kappa - 1$, with endpoint nonvanishing at $m = \kappa - 1$
    supplied by `h_top_ne_zero`),
    the sharp effectiveness threshold ($1 \le m \le \kappa - 2 \implies \notin \mathcal{P}$;
    $m = \kappa - 1 \implies \deg_{\mathrm{Wan}} = 1 + d(\kappa - 1)$), and all-degree Asai
    dimension $1 + 3d$ from `SignedShimuraInput` (split upper/lower Wan bounds + `[BSW17, Shi78, Yos95]`)
    and `HilbertAsaiInput` (monodromy & ideal dimension interface).
- **Explicitly disclosed unformalized paper-internal steps:**
  The following geometric, arithmetic, and motivic components of the paper remain outside this
  Lean formalization and are recorded honestly in `CLAIM_MAP.tsv` as `Partial (...)`:
  1. Geometric Kuga--Sato / Shimura-curve / PEL interior cohomology constructions and Hecke
     correspondences (Props. 2.1--2.2, §§6.2--6.3);
  2. Scheme-level connected subgroup equalities $G_\ell^\circ = \operatorname{MT}_{\mathbb{Q}_\ell}$,
     connectedness/Goursat product construction from Galois representations, and local $L$-packet
     descent (Props. 3.1--3.3, Thms. 1, 6.3--6.6, 6.8);
  3. Ideal membership `hodge_nontrivial_ideal` in `ReductiveIdealSystem`, monodromy product
     dimensions up to `finrank`, and the joint disjointness lower bound `h_disjoint_lower`
     in `RelativeNoriInput` are interface premises for the dimensional-squeeze rows, not
     cited external theorems;
  4. Generic-point transfer from `darboux_monomials_algebraicIndependent` to actual complex
     periods, full period-ring intersections in $K^{\mathrm{alg}}$ (Thm. 5.3), Yoshida's
     factorization-to-transcendence-degree transfer (Thm. 6.7(3)), and infinite-case reduction
     in Thm. 7.2;
  5. Note on `spin4_to_so4_exact_kernel_and_dim`: proves the Kronecker multiplicativity,
     orthogonal form preservation, exact kernel $\{(I_2, I_2), (-I_2, -I_2)\}$ on $\mathrm{SL}_2 \times \mathrm{SL}_2$,
     and $\dim_K \mathfrak{so}_4 = 6$ (surjectivity of $\mathrm{Spin}_4 \twoheadrightarrow \mathrm{SO}_4$
     as algebraic groups over $\overline{K}$ is distinct from surjectivity on $K$-points);
  6. Note on `thm_6_6_asai_real_quadratic`: proves $\operatorname{trdeg} = 1 + 6[E_f : \mathbb{Q}]$,
     which equals $7$ specifically when $[E_f : \mathbb{Q}] = 1$;
  7. Note on `nonvacuity_all_hypotheses`: the `RatFunc ℚ` witnesses verify logical consistency
     and non-vacuity of every input record (including simultaneous Kurokawa $\kappa = 20$
     consistency), rather than realizing a genuine Siegel or Hilbert eigenform.

## 2. Proof Methods

- `darboux_monomials_algebraicIndependent` proves `AlgebraicIndependent K` over **any** field
  $K$ directly via injectivity of the additive exponent map `darbouxExpMap r` on `Finsupp`,
  bypassing Jacobian/characteristic-$0$ restrictions.
- `sym3_phi_embedding_rigidity` proves trivial kernel of $\Phi(A) = (\det A)^{-1}\operatorname{Sym}^3(A)$
  directly from matrix entries over any field of characteristic $\neq 2, 3$ without passing to
  eigenvalues over an algebraic closure.
- `quadric_irreducible_and_no_hth_root` proves irreducibility of $X_0 X_2 + X_1 X_3$ via
  `MvPolynomial.finSuccEquiv` linear degree + coprimality, substitution injectivity via an
  explicit left inverse, and the cleared-denominator no-$h$-th-root obstruction via
  `Polynomial.natTrailingDegree` in `(K[t])[q]`.
