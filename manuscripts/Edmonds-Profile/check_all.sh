#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
scratch="$(mktemp -d)"
trap 'rm -rf "$scratch"' EXIT
for test in profile family reduction; do
  python3 -B "check_${test}.py" > "$scratch/${test}.txt"
  diff -u "${test}_results.txt" "$scratch/${test}.txt"
  echo "PASS $test"
done
cd experiments
for test in jets field_design interleave separated export_example audit; do
   python3 -B "$test.py" > "$scratch/$test.txt"
   diff -u "${test}_results.txt" "$scratch/$test.txt"
   echo "PASS $test"
done
