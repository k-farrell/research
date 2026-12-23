#!/bin/sh
# Run from any directory with the pinned Lean toolchain available.
set -eu
cd "$(dirname "$0")"
lean --version
lake --log-level=error build PutVerification
report=$(lake env lean Audit.lean)
printf '%s\n' "$report"
expected=$(awk '/^#print axioms /{ print $3 }' Audit.lean)
for name in PutVerification.theorem_one PutVerification.finite_counterexample_stock \
    PutVerification.finite_counterexample_measure $expected; do
  line="'$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
  if ! printf '%s\n' "$report" | grep -Fqx "$line"; then
    echo "Missing or unexpected axiom report for $name" >&2
    exit 1
  fi
done
# Use a fresh process for each proof module to bound memory use.
# PutVerification.lean is an import-only index.
lake env sh -ec '
  for path in PutVerification/*.lean; do
    module=${path##*/}
    leanchecker --verbose "PutVerification.${module%.lean}"
  done
'
echo "Build, axiom audit and kernel replay passed."
