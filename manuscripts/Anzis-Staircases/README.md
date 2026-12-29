# The Anzis bound for arithmetic progressions and a conditional law for Hankel blocks

Kareem Ibrahem | 28 December 2026

Read `Anzis-Staircases.pdf` alongside `Statement.lean`. The entry theorem is `Anzis.main` in `Verification.lean`.

## Scope of verification

The main theorem gives the exact count on finite lists of symbols for the row-reversed Jacobi–Trudi matrix with step d − 1, 1 ≤ d ≤ k and p ≥ d. `Anzis.bound` proves the inequality in that range. The verification also checks `Anzis.extension`, `Anzis.generalized` and `Anzis.conditional`. The complete first-row trichotomy, complementary parameter ranges and conjugation are proved in the manuscript. The inequality for arbitrary partitions remains open here.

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

## Additional finite checks

Run `python3 examples.py` with Python 3.10 or later and compare the result with `Examples.txt`. Only the standard library is needed. The script enumerates the two binary examples and tests the conditional law for the block widths listed in the output. These finite comparisons supplement the proofs.

## Rebuild the paper

Use a TeX Live installation with the packages listed in `style.tex`. Run the command twice to resolve cross-references.

```sh
pdflatex -halt-on-error Anzis-Staircases.tex
pdflatex -halt-on-error Anzis-Staircases.tex
```

Kareem Ibrahem is the sole author. He made extensive use of both OpenAI tools and Claude, Anthropic's AI model, in developing the Anzis proof and preparing this manuscript. He takes responsibility for the mathematical claims.
