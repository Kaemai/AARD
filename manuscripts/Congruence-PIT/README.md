# Two-ended congruence tests for polynomial identities in affine matrix products

Kareem Ibrahem | 28 December 2026

Read `Congruence-PIT.pdf` alongside `Statement.lean`. The entry theorem is `TwoEnd.main` in `Verification.lean`.

## Scope of verification

Lean checks the two-ended search and the quadratic identity test over commutative rings. The left steps require specified two-sided inverses. The search distinguishes an unavailable admissible path from a negative answer. The manuscript proves the truncation and coefficient representation results, the cost bound and examples. The polynomial-time guarantee is conditional on the path rank bound. Unrestricted PIT remains open here.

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
pdflatex -halt-on-error Congruence-PIT.tex
pdflatex -halt-on-error Congruence-PIT.tex
```

Kareem Ibrahem is the sole author. OpenAI tools were used extensively in this work. The author takes responsibility for any version submitted for publication.
