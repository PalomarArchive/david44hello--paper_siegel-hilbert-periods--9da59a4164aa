#!/usr/bin/env python3
"""Check the dependency reports for the declarations in CLAIM_MAP.tsv."""
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
import csv
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")


def claims():
    with (ROOT / "CLAIM_MAP.tsv").open(encoding="utf-8", newline="") as source:
        rows = list(csv.DictReader(source, delimiter="\t"))
    names = [item["declaration"] for item in rows]
    if len(names) != len(set(names)):
        sys.exit("Duplicate declaration in CLAIM_MAP.tsv.")
    for item in rows:
        path = ROOT / (item["module"].replace(".", "/") + ".lean")
        if not path.is_file():
            sys.exit(f"Missing module for {item['declaration']}.")
    return names


def check_reports(names, text):
    results = REPORT.findall(text)
    if [name for name, _ in results] != names:
        sys.exit("The Lean reports do not exactly match CLAIM_MAP.tsv.")
    for name, entries in results:
        extra = {entry.strip() for entry in entries.split(",") if entry.strip()} - STANDARD
        if extra:
            sys.exit(f"Unexpected dependencies for {name}: {sorted(extra)}")


def main():
    names = claims()
    expected = re.findall(r"^#print axioms (\S+)$", (ROOT / "Audit.lean").read_text(), re.M)
    if expected != names:
        sys.exit("Audit.lean and CLAIM_MAP.tsv differ.")
    result = subprocess.run(["lake", "env", "lean", "Audit.lean"], cwd=ROOT,
                            stdout=subprocess.PIPE, text=True)
    print(result.stdout, end="")
    result.check_returncode()
    check_reports(expected, result.stdout)
    print(f"Verified {len(names)} mapped TauCeti declarations (strictly standard logical constants).")


if __name__ == "__main__":
    main()
