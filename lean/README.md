# Siegel and Hilbert–Asai periods, critical values and mixed period bounds under explicit hypotheses

The [front page](../README.md) links to the paper and the original code release.

Lean compares four conditional theorems. In common Lie coordinates it proves
all-prime dimension formulas and subgroup equality at the specified comparison
primes. Given period formulas and volume bounds, it derives the sharp Siegel and
Hilbert critical-value thresholds, including the weight-20 degrees 80, 86 and 92.
It also proves root exclusion with algebraic descent, affine-basis independence
from a signed-family orbit bound and factorization, and a mixed period inequality
over a one-motive base from explicit geometric and reduction hypotheses.
The paper supplies the automorphic realizations, orbit and volume inputs and
the passage to actual motivic groups.

The [guide](WHAT_TO_READ.md) describes the assumptions and proof files.
[RegistryChallenge.lean](RegistryChallenge.lean) states the four targets independently
using only Mathlib imports. Its four open proofs serve as comparison placeholders.
[RegistrySolution.lean](RegistrySolution.lean) imports the proofs. The solution and
library have no open proofs or custom axioms.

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
Verified 38 mapped declarations, including all 4 comparison targets.
```

For the statements and their axiom reports alone, run `lake env lean PrintAxioms.lean`
after building. The [guide](WHAT_TO_READ.md) includes the Comparator commands.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See [LICENSE](../LICENSE).
