# Coverage of the supporting library

The [guide](WHAT_TO_READ.md) explains the **four conditional comparison targets**.
The [claim map](CLAIM_MAP.tsv) contains those four rows and the following
34 supporting declarations from [the statement catalog](SiegelHilbert118/Paper/Statements.lean).

* **Nineteen unconditional results** include the symplectic, orthogonal and
  traceless Lie dimensions, the complementary minor identity, polynomial
  independence on the Darboux specialization and the odd determinant theorem.
  One of the nineteen constructs simultaneous examples for the original input
  records. These examples show consistency of those records. They do not
  realize automorphic forms or witness every additional hypothesis of the four
  comparison targets.
* **Fifteen conditional deductions** include two critical-value calculations
  and the earlier dimension formulas. The records in
  [Hypotheses.lean](SiegelHilbert118/Defs/Hypotheses.lean) include geometric
  facts used in the paper. Several of these facts encode its own intermediate
  arguments. In particular, the original dimension calculations take monodromy
  product dimensions and Hodge ideal membership as inputs. The original mixed
  calculation takes the joint lower bound as input.

## What the four comparison proofs add

The comparison results use the original critical-value proofs and concrete Lie
dimension calculations. The group proof derives simultaneous fullness from
pairwise data. The mixed proof derives the joint lower bound from a weight
separation argument and a geometric tangent inclusion. The field arguments
prove root exclusion after descent and derive the signed field degree and
affine-basis independence from the whole-family lower bound. These four proofs
do not assume the original records for the numerical group or mixed reductions.

[PeriodFields.lean](SiegelHilbert118/Proofs/PeriodFields.lean) adapts the
Mathlib field arguments from the [companion source](https://github.com/david44hello/paper_siegel-hilbert-periods/blob/v1.10/lean_tauceti/SiegelHilbert118TauCeti/Proofs/TauCetiFieldTrdeg.lean).
This version depends on Mathlib alone. The original paper release has its
own comparison list and a separate companion project.

## Reading the checks

`Audit.lean` requests all 38 axiom reports. `PrintAxioms.lean` shows the types
and reports for the four compared results. Only `propext`, `Classical.choice`
and `Quot.sound` are permitted. Each mathematical assumption occurs in a type
or in the definition of an input record. None becomes a global axiom.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See [LICENSE](../LICENSE).
