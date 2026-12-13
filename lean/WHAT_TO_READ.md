# What to Read

A concise guide to the files in this Lean 4 formalization:

1. **`SiegelHilbert118/Defs/Basic.lean`** — Pure Mathlib trust-surface definitions:
   `symplecticJ`, `bettiFInf`, `IsGSp4`, `IsSp4`, `sp4LieSubmodule`, `gsp4LieSubmodule`,
   `sl2LieSubmodule`, `kronecker2x2`, `so4FormS`, `so4LieSubmodule`, `sym3Matrix`, `sym3J`,
   `sym3Phi`, `doubleTransposition`, `centralizerDoubleTransp`, `PreservesTwoBlockPartition`,
   `SiegelWeight`, `kurokawa20Weight`, `peterssonQuadric`, `darbouxSpecMatrix`, `stdGammaRegular`,
   `IsCriticalStd`, `wanDegreeStd`, `HilbertWeight`, `IsF2AffineBasis`, `affineExponentMatrix`,
   `IsPureTensor`, `partialConj`, `flatteningMinor`, `SimpleLieType`, and `AdjointWeightSeparated`.
2. **`SiegelHilbert118/Defs/Hypotheses.lean`** — Transparent external-input and partial-reduction
   interface records (`SNCSuspensionInput`, `InteriorCohomologyInput`, `F0OrbitInput`,
   `ReductiveIdealSystem`, `SiegelCollectionInput`, `SiegelStdLInput`, `WanBoundsModel`,
   `HilbertAsaiInput`, `SignedShimuraInput`, `RelativeNoriInput`), all concretely inhabited by
   `nonvacuity_all_hypotheses`.
3. **`SiegelHilbert118/Paper/Statements.lean`** — Complete 34-declaration statement catalog
   linking directly to the four proof modules.
4. **Proof modules (`SiegelHilbert118/Proofs/`):**
   - `Section2_3_Siegel.lean` — Sections 2--3 proofs (14 declarations).
   - `Section4_5_StandardL.lean` — Sections 4--5 proofs (9 declarations).
   - `Section6_HilbertAsai.lean` — Section 6 proofs (8 declarations).
   - `Section7_Disjointness.lean` — Section 7 proofs and simultaneous concrete non-vacuity
     witnesses on `RatFunc ℚ` (3 declarations).
5. **Verification files:**
   - `RegistryChallenge.lean`, `RegistrySolution.lean`, `comparator.json` — 10-target Comparator
     challenge/solution pair.
   - `CLAIM_MAP.tsv`, `Audit.lean`, `PrintAxioms.lean`, `FROZEN_STATEMENTS_SHA256SUMS` — machine-
     checked claim mapping and hash lock.
   - `scripts/check.sh`, `scripts/audit.py`, `scripts/kernel_replay.sh` — automated verification
     and kernel-replay scripts.
   - `AUDIT_NOTES.md` — explicit scope boundary, partial-vs-full attribution, and proof methods.
