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
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:${LEAN_PATH:-}"
modules=(Statement Verification Profile Hybrid Difference Calibration)
for mod in "${modules[@]}"; do
    echo "Checking $mod.lean"
    lean -DwarningAsError=true -o "$work/$mod.olean" "$mod.lean" | tee "$work/$mod.log"
done
# Print complete axiom reports and require the standard kernel dependencies only.
python3 - "$work" <<'PY'
import pathlib,re,sys
out="\n".join(p.read_text() for p in pathlib.Path(sys.argv[1]).glob("*.log"))
reports=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", out)
expected=set("""Edmonds.main Edmonds.Profile.counts_mono
Edmonds.Hybrid.grid Edmonds.Hybrid.escape Edmonds.Hybrid.closed_trial
Edmonds.Difference.push_through Edmonds.Difference.left_difference
Edmonds.Difference.resolvent_difference Edmonds.Difference.telescope
Edmonds.Calibration.certificate_kernel Edmonds.Calibration.solution_in_range
Edmonds.Calibration.certified_response""".split())
seen={name for name,_ in reports} | set(re.findall(r"'([^']+)' does not depend on any axioms",out))
if expected-seen:
    raise SystemExit("Missing axiom reports for "+str(sorted(expected-seen)))
for name,ax in reports:
    other=set(t.strip() for t in ax.split(","))-{"propext","Classical.choice","Quot.sound"}
    if other:
        raise SystemExit(name+" has additional axioms "+str(sorted(other)))
print("PASS. All local sources rebuilt. Axiom reports accepted.")
PY
