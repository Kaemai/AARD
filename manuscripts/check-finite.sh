#!/usr/bin/env bash
# Run from any directory. All comparisons are local.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
if [[ -n "${PYTHONOPTIMIZE:-}" && "${PYTHONOPTIMIZE}" != 0 ]]; then
  echo "Run with Python assertions enabled." >&2
  exit 1
fi
tempdir="$(mktemp -d)"
trap 'rm -rf "$tempdir"' EXIT
check_transcript() {
  local project="$1" source="$2" transcript="$3"
  echo "== $project =="
  (cd "$project" && python3 "$source") > "$tempdir/output"
  diff -u "$project/$transcript" "$tempdir/output"
  echo "Matched $transcript"
}
check_transcript Anzis-Staircases examples.py Examples.txt
for project in Anzis-Weighted-Extensions Anzis-Polynomial-Relations Anzis-Joint-Ranks; do
  echo "== $project =="
  bash "$project/check.sh"
done
for project in Ram-Restrictions Ram-Order; do
  check_transcript "$project" finite.py Finite-checks.txt
done
echo "== AARD =="
(cd AARD && python3 run_checks.py)
echo "== Edmonds-Profile =="
bash Edmonds-Profile/check_all.sh
echo "== Cancellation-Order =="
bash Cancellation-Order/check.sh
echo "All finite checks passed."
