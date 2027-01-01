#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
"${CXX:-g++}" -std=c++17 -O3 -UNDEBUG testboundary.cpp -o "$work/testboundary"
"$work/testboundary" > "$work/boundary.txt"
diff -u boundary.txt "$work/boundary.txt"
cat "$work/boundary.txt"
