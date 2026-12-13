# Formal Verification in Lean 4: *Siegel $\mathrm{GSp}_4$ and Hilbert Automorphic Motives*

This repository contains a Lean 4 (`v4.35.0`, Mathlib `v4.35.0`, `module` mode) formalization
of the algebraic, group-theoretic, combinatorial, invariant-theoretic, valuation-theoretic,
and conditional effectiveness / dimensional-reduction core of:

> *All-Prime Mumford–Tate and Grothendieck's Period Conjecture Hold for Siegel and Hilbert–Asai Motives; Kurokawa's Degree Equals 11 with Sharp $L$-Value Thresholds*

*(Note: theorem numbers in `CLAIM_MAP.tsv` match `v1.23`; line numbers in `CLAIM_MAP.tsv` refer to the baseline source manuscript.)*

Licensed under the Apache License 2.0 (see `LICENSE`).

## Scope and Trust Boundary

- **Zero custom global assumptions:** Every proved declaration depends strictly on Lean's three
  standard logical constants (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`
  in any solution module and zero compiler warnings.
- **Unconditional pure-Mathlib results (19 declarations: 18 algebraic/group-theoretic/combinatorial theorems + 1 simultaneous non-vacuity witness theorem, including 8 of 10 Comparator targets):**
  1. `sp4_finrank` (Comparator): $\dim_K \mathfrak{sp}_4(K) = 10$ and $\dim_K \mathfrak{gsp}_4(K) = 11$ over any field $K$ with $\operatorname{char} K \neq 2$.
  2. `centralizer_double_transposition_d8` (Comparator): $|C_{S_4}((0\ 1)(2\ 3))| = 8$, $C_{S_4}((0\ 1)(2\ 3)) \simeq D_8$, $2$-block partition preservation, and index-$2$ block stabilizer for every transitive subgroup $\Gamma \le C_{S_4}(\iota)$.
  3. `sym3_phi_embedding_rigidity` (Comparator): over any field $K$ with $\operatorname{char} K \neq 2, 3$, $\Phi(A) = (\det A)^{-1}\operatorname{Sym}^3(A)$ is multiplicative on $\mathrm{GL}_2(K)$ ($\det A \neq 0$), satisfies $\Phi(A)^\top J_{\mathrm{sym3}} \Phi(A) = (\det A) J_{\mathrm{sym3}}$, has trivial kernel on $\mathrm{GL}_2(K)$, and its Hodge--Tate arithmetic progression forces $k_1 = 2k_2 - 3$ (impossible for scalar $\kappa \ge 4$).
  4. `even_lagrangian_obstruction`: for any Siegel weight $k_1 \ge k_2 \ge 3$, strict Hodge--Tate ordering $0 < k_2 - 2 < k_1 - 1 < w$, exclusion of $w/2$, and even-Lagrangian $2 + 2$ contradiction.
  5. `sl2_prod_no_alternating_form`: over any field $K$ with $\operatorname{char} K \neq 2$, every $\mathrm{SL}_2(K) \times \mathrm{SL}_2(K)$-invariant skew-symmetric bilinear form on $K^2 \otimes K^2 \cong K^4$ is $0$, whereas `so4FormS` is symmetric with $\det = 1$.
  6. `prop_2_3_symplectic_pairing`: over any field $K$ with $\operatorname{char} K \neq 2$, Betti $F_\infty$ satisfies $F_\infty^\top J F_\infty = -J$ with complementary isotropic eigenspaces.
  7. `prop_3_3_gl4_to_sp4_lift`: over any field $K$, $\mathrm{GL}_4$-to-$\mathrm{Sp}_4$ square-root conjugacy lift identity for invertible $a$ ($a^{-1} a = a a^{-1} = 1$) satisfying $a^2 = -J h^\top J h$, $a^\top J = J a$, and $a \varphi_1 = \varphi_1 a$.
  8. `inner_twist_orbit_count`: free finite group action orbit-count formula $|\Gamma| \cdot |S / \Gamma| = |S|$.
  9. `prop_4_2_complementary_minor` (Comparator): over any commutative ring $R$, exact complementary-minor identity $\det(a, A_2)\det(c, D_2) - \det(a, B_2)\det(c, C_2) = \mu \cdot q(P)$ for any $P J P^\top = \mu J$.
  10. `critical_std_char`: for even $\kappa \ge 4$, Böcherer archimedean gamma regularity iff $2 \le m \le \kappa - 2$ even or $3 - \kappa \le j \le -1$ odd.
  11. `darboux_monomials_algebraicIndependent` (Comparator): over any field $K$ with $x, y \neq 0$, the Darboux specialization matrix satisfies $P^\top J P = s^w J$ with $\det P = s^{2w}$ (nonzero when $s \neq 0$), $\det A = xy$, $\det C = zh$, $q = xz$, and for every $r \ge 0$ the $3r + 1$ monomials $(s, (x_i y_i, z_i h_i, x_i z_i)_{i=1}^r)$ are algebraically independent over $K$.
  12. `quadric_irreducible_and_no_hth_root` (Comparator): over any field $K$, irreducibility of $X_0 X_2 + X_1 X_3$, injectivity of quadric substitution $K[s, q] \to K[s, X_0, X_1, X_2, X_3]$, and cleared-denominator UFD no-$h$-th-root obstruction for $\lambda t^b q$ ($h \ge 2$, $\lambda \neq 0$, $Q \neq 0$).
  13. `lem_5_1_and_5_2_translation_weights`: Gysin stratum Hodge--Tate interval ($r + h \le n$) and translation-test weight arithmetic.
  14. `sl2_finrank_and_hilbert_ht`: over any field $K$ and any cohomological Hilbert weight ($d \ge 2$, $k_\tau \ge 2$ of uniform parity), $\dim_K \mathfrak{sl}_2(K) = 3$ and Hilbert labeled Hodge--Tate distinctness / exclusion of $w/2$.
  15. `spin4_to_so4_exact_kernel_and_dim` (Comparator): over any field $K$ with $\operatorname{char} K \neq 2$ and any Hilbert weight ($d \ge 2$, $k_\tau \ge 2$ of uniform parity), the Kronecker product on $\mathrm{SL}_2(K) \times \mathrm{SL}_2(K)$ is multiplicative, preserves symmetric nondegenerate `so4FormS` with exact kernel $\{(I_2, I_2), (-I_2, -I_2)\}$, $\dim_K \mathfrak{so}_4 = 6$, Poincaré parity sign $(-1)^2 (-1)^{k_1-2}(-1)^{k_2-2} = +1$ ($k_1, k_2 \ge 2$, $k_1 \equiv k_2 \pmod 2$), and Asai subset-sum unique min $0$ / max $W_{\mathrm{As}}$.
  16. `affine_basis_matrix_det_odd` (Comparator): for every $d$ and every $\mathbb{F}_2$-affine basis of $\mathbb{F}_2^d$, the integer exponent matrix has odd determinant ($\det M \equiv 1 \pmod 2$, $\det M \neq 0$), translation invariance, and finite-index $\mathbb{Z}$-lattice span.
  17. `segre_flattening_and_partial_conj_basis`: over any field $K$ with $\operatorname{char} K \neq 2$, pure tensors annihilate all $2 \times 2$ flattening minors, coordinate rescaling commutes with partial complex conjugations, partial-conjugate $2 \times 2$ basis determinant is $-2 c_+ c_- \neq 0$ (for $c_+, c_- \neq 0$), and total Hodge weight sum satisfies $2 \sum_S (\kappa - 1)|S| = 2^d d(\kappa - 1)$.
  18. `lie_type_and_adjoint_weight_separation`: Lie-type separation ($\dim_{\mathbb{Q}} \mathfrak{sp}_4 = 10 \neq 3 = \dim_{\mathbb{Q}} \mathfrak{sl}_2$), adjoint Sen-weight separation ($w \ge w_{\min} \ge 3$ and $k_\tau \ge 3$), and $G_{\mathbb{Q}}$-transitivity exclusion.
  19. `nonvacuity_all_hypotheses`: concrete simultaneous witnesses inhabiting every external input record (via `RatFunc ℚ` over constant subfield `ℚ`, including simultaneous Kurokawa $\kappa = 20, w = 37$ witnesses).
- **Conditional effectiveness and dimensional-reduction theorems (15 declarations, including 2 Comparator targets):**
  - `thm_3_std_L_effectiveness` (Comparator): derives the sharp degree-$5$ standard $L$-value effectiveness phase transition ($3m < 2\kappa - 3 \implies \notin \mathcal{P}$ vs. $3m > 2\kappa - 3 \implies \in \mathcal{P}$ of exact Wan degree $2\kappa - 2 + 3m$), non-effectiveness of untwisted negative critical values / $I$ / $N$ / $c^\pm(W)$, exact $q$ degree $4\kappa - 5$, and Kurokawa $\Upsilon_{20}$ (six even indices $m \in \{2, 4, 6, 8, 10, 12\} \notin \mathcal{P}$; $m = 14, 16, 18 \mapsto 80, 86, 92$) from the period-comparison inputs (`SiegelStdLInput`) and split Lemma 5.1 upper / Lemma 5.2 lower Wan bounds (`WanBoundsModel`).
  - `thm_4_hilbert_L_effectiveness` (Comparator): derives the Hilbert critical $L$-value proportionality relation, non-effectiveness for nonzero critical values at $1 \le m \le \kappa - 2$, endpoint nonvanishing (supplied by `h_top_ne_zero`) and exact Wan degree $1 + d(\kappa - 1)$ at $m = \kappa - 1$, and all-degree Asai dimension $1 + 3d$ from `SignedShimuraInput` (split upper/lower Wan bounds) and `HilbertAsaiInput`.
  - Additional partial/dimensional-reduction rows (`prop_2_1`, `prop_2_2`, `prop_2_4`, `prop_3_1`, `prop_3_2`, `thm_1`, `prop_4_1`, `thm_2`, `thm_5_3`, `prop_6_1`/`lem_6_2`/`thm_6_3`, `thm_6_4`/`cor_6_5`, `thm_6_6` giving $1 + 6[E_f : \mathbb{Q}]$, equal to $7$ when $[E_f : \mathbb{Q}] = 1$, and `thm_5`) formalize the stated algebraic and dimensional deductions while leaving geometric scheme-level subgroup equalities ($G_\ell^\circ = \operatorname{MT}_{\mathbb{Q}_\ell}$), full period-ring intersections in $K^{\mathrm{alg}}$, and cited automorphic/motivic constructions outside the Lean trust surface, as documented per row in `CLAIM_MAP.tsv` and `AUDIT_NOTES.md`.

## Reproducing the Build and Verification

```bash
bash scripts/check.sh
bash scripts/kernel_replay.sh
```
