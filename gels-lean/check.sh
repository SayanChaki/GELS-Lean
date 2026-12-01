#!/usr/bin/env bash
# Build the GELS formalisation and audit it: compile, print axioms, check for sorry/admit.
set -euo pipefail
cd "$(dirname "$0")"

command -v lake >/dev/null || { echo "lake not found: install elan (see README.md, section 1)"; exit 1; }

echo "== 1/4  Fetching prebuilt Mathlib (first run only; ~5 GB)"
lake exe cache get

echo "== 2/4  Building the proofs"
lake build

echo "== 3/4  Axioms used by each main theorem (expected: propext, Classical.choice, Quot.sound)"
out=$(lake env lean GELS/AxiomCheck.lean 2>&1)
echo "$out"
if echo "$out" | grep -q "sorryAx"; then echo "FAIL: some proof uses sorry"; exit 1; fi
if echo "$out" | grep -o "axioms: \[[^]]*\]" | grep -vq "^axioms: \[\(propext\|Classical.choice\|Quot.sound\)\(, \(propext\|Classical.choice\|Quot.sound\)\)*\]$"; then
  echo "FAIL: unexpected axiom"; exit 1
fi

echo "== 4/4  Placeholder proofs"
if grep -rnwE "sorry|admit" GELS/ --include=*.lean | grep -v "AxiomCheck.lean"; then
  echo "FAIL: found sorry/admit"; exit 1
fi
echo "none"

echo
echo "ALL CHECKS PASSED: every proof compiles, no sorry, only standard axioms."
