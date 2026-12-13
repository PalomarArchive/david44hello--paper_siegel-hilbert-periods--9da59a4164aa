# What to Read — SiegelHilbert118TauCeti

*Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).*

A guided reading order for inspecting this Phase-2 `TauCeti` companion formalization:

1. **`CLAIM_MAP.tsv`** — The complete 16-row index pairing every paper reference to its exact Lean declaration in `SiegelHilbert118TauCeti.Paper.Statements`.
2. **`SiegelHilbert118TauCeti/Paper/Statements.lean`** — All 16 public theorem statements in one single-writer file, organized into Lane A (`P2.1`--`P2.8`: algebraic group schemes, Hodge structures, and representation theory) and Lane B (`P2.9`--`P2.16`: real-coefficient semialgebraic volumes, matrix coefficients, field-level transcendence/algebraic independence, and Tannakian reconstruction).
3. **`SiegelHilbert118TauCeti/Defs/Basic.lean`** — Every auxiliary definition appearing in the 16 statements (`sp4PowerHopf`, `sl2PowerHopf`, `so4PowerHopf`, `so4BilinForm`, `sl2ProdRep`, `primitiveExt2`, `HasRealSemialgebraicVolume`, `matrixCoeff`, `rightRegularRep`, `weightedPolyDeg`, `yoshidaProduct`, `IsF2AffineBasis`).
4. **`AUDIT_NOTES.md`** — Exact theorem-by-theorem scope disclosures, sign conventions, conditional clauses, and verification commands.
5. **Proof modules** (`SiegelHilbert118TauCeti/Proofs/`):
   - `TauCetiGroupHodge.lean` (`P2.1`--`P2.3`)
   - `TauCetiRepTheory.lean` (`P2.4`--`P2.8`)
   - `TauCetiSemialgWan.lean` (`P2.9`, `P2.10`, `P2.15`)
   - `TauCetiFieldTrdeg.lean` (`P2.11`--`P2.14`, `P2.16`)
6. **Verification scripts:** `scripts/check.sh`, `Audit.lean`, `scripts/audit.py`, and `FROZEN_STATEMENTS_SHA256SUMS`.
