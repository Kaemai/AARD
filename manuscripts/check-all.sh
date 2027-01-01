#!/usr/bin/env bash
# One shared Mathlib installation, independent clean project builds.
set -euo pipefail
cd "$(dirname "$0")"
if [[ -z "${MATHLIB_DIR:-}" ]]; then
    (cd Anzis-Staircases && lake exe cache get)
    # Lake installs transitive dependencies beside mathlib in this layout.
    # Reuse its fully resolved environment, including those dependencies.
    root="$PWD"
    for p in Anzis-Staircases Edmonds-Profile Congruence-PIT Ram-Restrictions Ram-Order Affine-ROABP Anzis-Overlaps-Lean; do
        echo "== $p =="
        (cd Anzis-Staircases && lake env bash "$root/$p/verify.sh" --lake-env)
    done
else
    for p in Anzis-Staircases Edmonds-Profile Congruence-PIT Ram-Restrictions Ram-Order Affine-ROABP Anzis-Overlaps-Lean; do
        echo "== $p =="
        bash "$p/verify.sh"
    done
fi
echo "All seven Lean projects passed."
