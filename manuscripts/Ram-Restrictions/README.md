# Counting restrictions of partial linear maps by a determinant quotient

Kareem Ibrahem | 28 December 2026

Read `Ram-Restrictions.pdf` alongside `Statement.lean`. The entry theorem is `Restrictions.main` in `Verification.lean`.

## Scope of verification

For Ram's Problem 2.7, Lean derives a determinant quotient from finite factorization and triangularity hypotheses. It also proves a fibre equivalence for partial linear maps. The manuscript gives the type classification, verifies the kernel conditions, calculates the exponents and proves polynomiality and the complexity statements.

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

Run `python3 finite.py` with Python 3.10 or later and compare the result with `Finite-checks.txt`. Only the standard library is needed. Both Ram projects include this same test. It checks determinant counts on 6,569 ordered type pairs and chains on 1,057 strict intervals. It enumerates shifts and primary blocks at t and t − 1 through dimension four over the binary and ternary fields. Larger dimensions use shifts alone, through six over the binary field and five over the ternary field. These finite comparisons supplement the proofs.

## Rebuild the paper

Use a TeX Live installation with the packages listed in `style.tex`. Run the command twice to resolve cross-references.

```sh
pdflatex -halt-on-error Ram-Restrictions.tex
pdflatex -halt-on-error Ram-Restrictions.tex
```

Kareem Ibrahem is the sole author. OpenAI tools were used extensively in this work. The author takes responsibility for any version submitted for publication.
