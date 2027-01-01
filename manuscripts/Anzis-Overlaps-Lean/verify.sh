#!/usr/bin/env bash
# Recheck all local modules in a new directory. No project oleans are reused.
set -euo pipefail
cd "$(dirname "$0")"
if [[ -z "${MATHLIB_DIR:-}" && "${1:-}" != "--lake-env" ]]; then
    if [[ ! -d .lake/packages/mathlib ]]; then
        lake exe cache get
    fi
    exec lake env bash ./verify.sh --lake-env
fi
if [[ -n "${MATHLIB_DIR:-}" ]]; then
    root="$(cd "$MATHLIB_DIR" && pwd)"
    test -d "$root/.lake/build/lib/lean/Mathlib" || {
        echo "Expected compiled Mathlib v4.19.0 in MATHLIB_DIR" >&2
        exit 1
    }
    export LEAN_PATH="$root/.lake/build/lib/lean"
    for pkg in "$root"/.lake/packages/*; do
        if [[ -d "$pkg/.lake/build/lib/lean" ]]; then
            export LEAN_PATH="$LEAN_PATH:$pkg/.lake/build/lib/lean"
        fi
    done
fi
version="$(lean --version)"
echo "$version"
[[ "$version" == *"version 4.19.0,"* ]] || { echo "Lean 4.19.0 required" >&2; exit 1; }
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
python3 -B verify.py
