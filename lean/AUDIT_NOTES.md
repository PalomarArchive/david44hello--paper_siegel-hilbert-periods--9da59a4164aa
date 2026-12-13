# Coverage of the supporting library

The [guide](WHAT_TO_READ.md) explains the sole compared result,
`SiegelHilbert118.hilbert_critical_periods`. The [claim map](CLAIM_MAP.tsv)
also lists 37 supporting results. Of these, 34 come from the
[statement catalog](SiegelHilbert118/Paper/Statements.lean).

* **Nineteen unconditional results** include the symplectic, orthogonal and
  traceless Lie dimensions, the complementary minor identity, polynomial
  independence on the Darboux specialization and the odd determinant theorem.
  One of the nineteen constructs simultaneous examples for the original input
  records. These examples show consistency of those records. They do not
  realize automorphic forms or witness all hypotheses of the selected theorem.
* **Fifteen conditional deductions** include two critical-value calculations
  and the earlier dimension formulas. The records in
  [Hypotheses.lean](SiegelHilbert118/Defs/Hypotheses.lean) include geometric
  facts used in the paper. Several of these facts encode its own intermediate
  arguments. In particular, the original dimension calculations take monodromy
  product dimensions and Hodge ideal membership as inputs. The original mixed
  calculation takes the joint lower bound as input.

## Three further supporting results

The library retains `all_prime_periods`, `siegel_critical_periods` and
`mixed_period_inequality` as conditional results outside the comparison.
They treat the group and field calculations in common Lie coordinates,
the Siegel thresholds and root obstruction, and the mixed period bound.

[PeriodFields.lean](SiegelHilbert118/Proofs/PeriodFields.lean) adapts the
Mathlib field arguments from the [companion source](https://github.com/david44hello/paper_siegel-hilbert-periods/blob/v1.10/lean_tauceti/SiegelHilbert118TauCeti/Proofs/TauCetiFieldTrdeg.lean).
This version depends on Mathlib alone. The original paper release has its
own comparison list and a separate companion project.

## Reading the checks

`Audit.lean` requests all 38 axiom reports. `PrintAxioms.lean` shows the type
and report for the selected result. Only `propext`, `Classical.choice`
and `Quot.sound` are permitted. Each mathematical assumption occurs in a type
or in the definition of an input record. None becomes a global axiom.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See [LICENSE](../LICENSE).
