# Affine-basis independence of signed Hilbert periods and critical values

Dave Goel

The single comparison is a conditional result on signed Hilbert periods.
Given signed comparison, critical-value ratios, endpoint nonvanishing and
volume estimates, Lean derives the effectiveness threshold and exact top
Wan degree. With Yoshida factorization and a lower bound for the field of
the entire signed Betti family, it proves transcendence degree d + 2 for
the field of t and all signed periods. Every affine basis of d + 1 signatures
gives two separate algebraically independent families over k. One consists
of t and the selected periods. The other consists of t and one nonzero
critical value for each selected sign. The paper supplies the geometric
and automorphic inputs.

[Theorem 4(3) and Theorem 6.7(3)](https://doi.org/10.5281/zenodo.25165241)
motivate the [single statement](lean/RegistryChallenge.lean).
The [proof guide](lean/WHAT_TO_READ.md) explains why the lower bound for the
whole family leads to independence for every affine basis.
The [Lean project](lean/README.md) checks 38 mapped declarations, of which
37 are supporting results outside the comparison.

This code-only edition uses Mathlib. The paper, its TeX source and the separate
TauCeti project remain in the [paper release](https://github.com/david44hello/paper_siegel-hilbert-periods/tree/v1.10).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See [LICENSE](LICENSE).
