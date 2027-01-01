#!/usr/bin/env bash
# Reproduce every included transcript with the Python standard library.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
if [[ -n "${PYTHONOPTIMIZE:-}" && "${PYTHONOPTIMIZE}" != 0 ]]; then
    echo "Enable Python assertions before running the checks." >&2
    exit 1
fi
scratch="$(mktemp -d)"
trap 'rm -rf "$scratch"' EXIT
for test in endpoint moments tracecheck; do
    python3 "$test.py" > "$scratch/current.txt"
    diff -u "$test.txt" "$scratch/current.txt"
    echo "Matched $test.txt"
done
{
    python3 check.py 2 2 0 2 3 6 7 --prefix 41/64
    python3 check.py 2 0 0 1 2 3 4 --prefix 3/4
} > "$scratch/current.txt"
diff -u examples.txt "$scratch/current.txt"
echo "Matched examples.txt"
