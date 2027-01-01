#!/usr/bin/env bash
# Typeset the papers into build/ (or the specified output directory).
set -euo pipefail
destination="$(pwd)/build"
if [[ $# -gt 0 ]]; then
    mkdir -p "$1"
    destination="$(cd "$1" && pwd)"
fi
cd "$(dirname "$0")"
scratch="$(mktemp -d)"
trap 'rm -rf "$scratch"' EXIT
cp ./*.tex "$scratch/"
projects=(Anzis-Staircases Anzis-Weighted-Extensions Anzis-Polynomial-Relations Anzis-Joint-Ranks Edmonds-Profile Congruence-PIT Cancellation-Order Ram-Restrictions Ram-Order Affine-ROABP AARD)
for project in "${projects[@]}"; do
    mkdir "$scratch/$project"
    cp "$project"/*.tex "$scratch/$project/"
done
typeset_paper() {
    local folder="$1" source="$2" name="$3" pass
    echo "Building $name.pdf"
    (
        cd "$scratch/$folder"
        for pass in 1 2 3; do
            pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error \
                -jobname="$name" "$source.tex" > "$name.stdout" || {
                tail -n 40 "$name.stdout" >&2
                exit 1
            }
        done
        if grep -E 'undefined references|Citation .*undefined|Reference .*undefined|multiply defined' "$name.log"; then
            echo "Unresolved references in $name" >&2
            exit 1
        fi
        grep -E 'Overfull|Warning' "$name.log" || true
        mkdir -p "$destination/$folder"
        cp "$name.pdf" "$destination/$folder/"
    )
}
typeset_paper . Review-Guide Review-Guide
typeset_paper . Open-Questions Open-Questions
for project in "${projects[@]}"; do
    if [[ "$project" == AARD ]]; then
        typeset_paper AARD AARD AARD-Manuscript
    else
        typeset_paper "$project" "$project" "$project"
    fi
done
typeset_paper Edmonds-Profile Edmonds-Comparison Edmonds-Comparison
echo "Built fourteen PDFs in $destination"
