#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum -c FROZEN_STATEMENTS_SHA256SUMS
if grep -rnE '\b(sorry|admit|native_decide|unsafe|implemented_by|extern|csimp|axiom|debug.skipKernelTC)\b' \
  SiegelHilbert118.lean SiegelHilbert118 RegistrySolution.lean PrintAxioms.lean Audit.lean
then
  echo 'Unexpected construct in the solution or a probe.' >&2
  exit 1
else
  status=$?
  if ((status != 1)); then exit "$status"; fi
fi
test "$(grep -c '^  sorry$' RegistryChallenge.lean)" = 4
test "$(grep -ow 'sorry' RegistryChallenge.lean | wc -l)" = 4
if grep -nE '\baxiom\b' RegistryChallenge.lean; then
  echo 'Unexpected assumption in the comparison statements.' >&2
  exit 1
else
  status=$?
  if ((status != 1)); then exit "$status"; fi
fi
lake env lean --version
lake build
lake build RegistryChallenge RegistrySolution
python3 scripts/audit.py
