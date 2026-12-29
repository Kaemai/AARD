# Sharp width bounds for affine orbits of read-once oblivious branching programs

Kareem Ibrahem | 28 December 2026

Read `Affine-ROABP.pdf` alongside `Statement.lean`. The entry theorem is `Orbits.main` in `Verification.lean`.

## Scope of verification

Lean checks the selection argument at 3n factors, the matched-product cut bound and its transport by separate automorphisms. The manuscript relates these results to branching programs and gives the proof of sharpness, the intermediate cases with 2n + t factors for 0 ≤ t ≤ n, and the field descent argument.

## Rebuild the proofs

Use Bash, Python 3, Git and Elan. Run the following command from this directory.

```sh
bash verify.sh
```

The project specifies Lean 4.19.0 and Mathlib v4.19.0 (commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`). The Lake manifest fixes the dependency revisions. Allow network access on first use for the compiler, packages and Mathlib cache. If the initial download was interrupted, run `lake exe cache get` and retry.

For a standalone Mathlib v4.19.0 checkout with compiled dependencies in its own `.lake/packages` and Lean 4.19.0 on the path, use the following alternative. Replace the example path with the local checkout.

```sh
MATHLIB_DIR=/absolute/path/to/mathlib4 bash verify.sh
```

The supplied transcript `Lean-check.txt` records a build using local dependencies. The script compiles each local module into a fresh temporary directory with warnings treated as errors. It then checks the reported axiom dependencies against `propext`, `Classical.choice` and `Quot.sound`. The script reads the compiler output from that run. The saved transcript is for comparison only.

On systems with GNU coreutils, check the distributed files with `sha256sum -c SHA256SUMS` before rebuilding the PDF.

## Rebuild the paper

Use a TeX Live installation with the packages listed in `style.tex`. Run the command twice to resolve cross-references.

```sh
pdflatex -halt-on-error Affine-ROABP.tex
pdflatex -halt-on-error Affine-ROABP.tex
```

Kareem Ibrahem is the sole author. OpenAI tools were used extensively in this work. The author takes responsibility for any version submitted for publication.
