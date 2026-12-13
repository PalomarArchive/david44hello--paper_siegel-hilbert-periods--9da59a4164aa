# Affine-basis independence of signed Hilbert periods and critical values

The [front page](../README.md) links to the paper and the original code release.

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

The [guide](WHAT_TO_READ.md) maps the hypotheses to Theorems 4(3) and 6.7(3).
[RegistryChallenge.lean](RegistryChallenge.lean) states the one target using
only Mathlib imports. Its single open proof serves as a comparison placeholder.
[RegistrySolution.lean](RegistrySolution.lean) imports the proof. The library
and solution contain no open proofs or custom axioms.

## How to verify

Install [elan](https://lean-lang.org/install/), Git and Python 3. In this directory
use the pinned toolchain and fetch the Mathlib cache on first use.

```sh
lake exe cache get
bash scripts/check.sh
```

The check verifies file hashes, builds the project and reads Lean's axiom reports.
Its last line should read

```text
Verified 38 mapped declarations, including the single comparison target.
```

For the selected theorem and its axiom report, run `lake env lean PrintAxioms.lean`
after building. The [guide](WHAT_TO_READ.md) includes the Comparator commands.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See [LICENSE](../LICENSE).
