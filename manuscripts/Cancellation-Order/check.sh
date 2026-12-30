#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ -n "${PYTHONOPTIMIZE:-}" && "${PYTHONOPTIMIZE}" != 0 ]]; then
    echo "Enable Python assertions before running the checks." >&2
    exit 1
fi
tmpdir="$(mktemp -d)"
trap 'rm -rf "$tmpdir"' EXIT
for name in overlap rectangular wide; do
    python3 -B "test_$name.py" > "$tmpdir/$name.txt"
    diff -u "$name-results.txt" "$tmpdir/$name.txt"
    echo "PASS $name"
done
