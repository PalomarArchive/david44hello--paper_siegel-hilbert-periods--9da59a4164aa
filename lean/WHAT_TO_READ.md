# Reading the period proofs

Start with [RegistryChallenge.lean](RegistryChallenge.lean). Each of its four theorems
has explicit mathematical hypotheses. The [paper](https://doi.org/10.5281/zenodo.25165241)
explains why they apply. The library does not construct the geometric realizations.
The following references use the published paper v1.23.

## 1. Common Lie coordinates for Theorems 1 and 4

[Simultaneous.lean](SiegelHilbert118/Proofs/Simultaneous.lean) proves
`all_prime_periods`. Each of the r factors (r ≥ 1) is a copy of
the same Lie algebra, either the symplectic Lie algebra of size four or the
traceless Lie algebra of size two. The embedding carries the
bracket to the commutator. Assume simplicity and zero center, the Tate projection,
full single-factor projections, pairwise separation and closure under brackets.
A bracket can kill a new coordinate while preserving all earlier zeros.
Simplicity restores the whole projection on the chosen factor after each step.
This proves simultaneous fullness. Hodge normality and one vector with nonzero
projections give fullness for the Hodge subspace as well.

The resulting dimensions at every prime are 1 + 10r or 1 + 3r. Equality of
subgroups uses injectivity of the supplied coordinate map on the comparison
class, so it applies only at primes in S. The intended all-prime cases use the
matching packet labels of Theorem 1, the extra conditions on the Shimura
realizations of Theorem 6.4 or the real-quadratic case of Theorem 6.6.
The rational Asai application in Theorem 6.8 uses S = {2}. The dyadic orbit
bound gives a lower bound on transcendence degree. The two additional upper
bounds give equality, including 11 for one symplectic factor and 7 for two
traceless factors. No eigenform, group scheme or comparison functor is constructed.

## 2. Siegel standard values in Theorems 2(1) and 3(2–3)

[CriticalValues.lean](SiegelHilbert118/Proofs/CriticalValues.lean) proves
`siegel_critical_periods`. Use an even scalar weight κ ≥ 4 and w = 2κ − 3.
The factors in `SiegelStdLInput` include the symplectic identities, Petersson
normalizations, Deligne determinants and critical-value ratios. These are the
specializations and comparisons in §§4.1–4.2, including the paper's restoration
of Euler factors and nonvanishing. The complementary minor calculation gives
the standard periods. For even 2 ≤ m ≤ κ − 2 the Tate exponent multiplying the
quadric is 3m − w, also for an arbitrary selected even primitive twist.
For the untwisted index 1 − m it is 2(1 − m) − w.

The paper supplies both inequalities in `WanBoundsModel` from Lemmas 5.1–5.2,
membership of quadric monomials in the extended ring and invariance under nonzero
base-field scalars. The formal proof rules out finite degree for negative powers
and matches the separate bounds for nonnegative powers. Thus exactly 3m > w
gives effectiveness, of degree 2κ − 2 + 3m. At κ = 20 the lower even indices
2 through 12 fail and 14, 16, 18 have degrees 80, 86, 92. The quadric has degree
4κ − 5. Both norms, both standard periods and the indicated negative values lie
in the extended ring outside the effective one.

The final implication also assumes independence of t and q and the single-quadric
algebraic descent from Theorem 3(1). A root in the proposed fraction field would
descend to k(t,q). [PeriodFields.lean](SiegelHilbert118/Proofs/PeriodFields.lean)
excludes it there by the order at q = 0 for every base-field multiple of
t^b q with nonzero coefficient, integer b and root order at least two.
The full ring intersections and the multi-form spin independence of Theorem 2(2)
remain outside the comparison.

## 3. Signed Hilbert values in Theorems 4(3) and 6.7

`hilbert_critical_periods` in [CriticalValues.lean](SiegelHilbert118/Proofs/CriticalValues.lean) takes degree d ≥ 2, even κ ≥ 4,
the signed comparison with one sign shift, the nonzero top value, the critical
ratios and the paper's upper and lower volume estimates. These give the Tate
exponent d(m − κ + 1) for each nonzero value at 1 ≤ m ≤ κ − 1. Values below
the top are then ineffective. The top degree is 1 + d(κ − 1).

For the independence clause assume Yoshida factorization up to nonzero base-field
multiples and the lower bound d + 2 for the field of t and **all** signed Betti
coordinates. Field inclusion through the signed periods into the field of t,
one product and d ratios forces equality and independence of these generators.
An odd determinant makes all signed products algebraic over those from any
affine basis over the field with two elements. Tate shifts and nonzero scalar
changes transfer independence to t and the chosen periods or nonzero critical
values. Each basis row may choose its own critical index. The paper identifies
t with 2πi and supplies the character, comparison and orbit arguments.

## 4. The one-motive case of Theorem 5 and Corollary 7.3

[MixedPeriods.lean](SiegelHilbert118/Proofs/MixedPeriods.lean) proves
`mixed_period_inequality`. In the joint Levi image, the base operator satisfies
δ³ = δ. The operator X³ − X isolates each higher weight direction on the
automorphic side. These directions generate the full ideal by hypothesis.
Right multiplication by the period matrix is injective since a right inverse is
given. With the orbit tangent inclusion and smooth fiber bound, this gives s
independent directions. The matrix field H is separate from the arithmetic base K.

Given algebraic generation over the one-motive field B, the chosen s coordinates
are a transcendence basis over B. The one-motive formula and the torsor and fiber-product
bounds fix the joint transcendence degree. A second field tower through the constant
quotient C forces both relative and quotient transcendence degrees from upper bounds. The supplied
reduction then gives the varying mixed inequality for the absolute transcendence
degree of L. This uses the one-motive Levi weights. The full infinite compositum
of Theorem 5(1) and the motivic interpretation of the two towers are outside Lean.

## Verification

[formalization.yaml](formalization.yaml) records the cited sources and their roles.
[CLAIM_MAP.tsv](CLAIM_MAP.tsv) locates the four compared results and 34 supporting
declarations. [AUDIT_NOTES.md](AUDIT_NOTES.md) explains the coverage of the latter.

After the [build](README.md), run the comparison with the pinned Lean release.

```sh
lake comparator
lake comparator --paranoid
```

The comparison checks the four theorem types and the permitted axiom list.
It does not check that the hypotheses hold for a particular motive. For library
replay, `bash scripts/kernel_replay.sh` requires the additional export checkers
listed at its start. The replay and comparison have different scopes.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See [LICENSE](../LICENSE).
