# AARD • Preservation, recovery and structured determinants

Kareem Ibrahem · 26 December 2026 · Research draft

Read [Preservation, recovery and structured determinants](AARD-Manuscript.pdf) for the consolidated project overview. The [Anzis manuscript](../Anzis-Staircases/Anzis-Staircases.pdf) gives the arithmetic-progression proof and the exact scope of the associated Lean work.

**Author statement.** Kareem Ibrahem made extensive use of both OpenAI tools and Claude, Anthropic’s AI model, throughout Arithmetic Abstraction and Relational Discovery (AARD), including development of the Anzis proof. He takes responsibility for the work.

The mathematical status of each result is given in the manuscript. The historical label register refers to the 408-page AARD report. External papers and earlier private project reports are cited in the manuscript and are not included in this package.

## Rebuild the manuscript

Use a standard TeX Live installation with the LaTeX extra, mathematics, recommended fonts and graphics packages. Run from the extracted folder with all files together.

```sh
pdflatex -jobname=AARD-Manuscript -interaction=nonstopmode -halt-on-error AARD.tex
pdflatex -jobname=AARD-Manuscript -interaction=nonstopmode -halt-on-error AARD.tex
pdflatex -jobname=AARD-Manuscript -interaction=nonstopmode -halt-on-error AARD.tex
```

The root file is AARD.tex. Its eight inputs follow the chapter order. Source text, references, tables and the orbit diagram are editable in these files. The page breaks separate arguments and can be adjusted when revising. Run LaTeX again after changing pagination.

## Reproduce the finite checks

Use Python 3.10 or later and GNU g++ with C++17 support. A compatible compiler can be selected through the CXX environment variable. Use ordinary Python with assertions enabled. Run the following command in a terminal in this directory.

```sh
python3 run_checks.py
```

The runner builds temporary executables, runs each calculation and compares its output against the nine supplied text logs. All checks are local, use standard libraries and require no network. The binary orbit enumeration and the translate census are the longer checks. The logs list exact field sizes, dimensions and counts.

| Program stem | What it checks |
| --- | --- |
| check_orbit | Rational seeds, simultaneous lists, lower bounds and endpoint obstructions |
| check_extension | Non-rational subspaces over quadratic extensions with base-field seeds |
| check_translates | All subspaces of binary 3 by 3 matrices up to row and column changes and transposition |
| check_couplings | Two-copy translates of the exceptional space and mutually vanishing diagonal offsets |
| check_triples | Separate degree-two exclusion check on the 27 residual triples |
| check_scc | Full three-copy degree-three criterion with the two-copy table rebuilt |
| check_windows | Column rank marginals, Durfee counterexample and alternating arms at m = 2 |
| check_skew | Polynomial differences by alternating rank |
| check_border | Core-dependent offsets and flags of kernel intersections |

For the directed-block convention, P_ij sits in block row i and column j. Eliminating block i changes the j-th diagonal offset by P_ji inv(X_i) P_ij. The four entries following “pair” in check_couplings.txt are the two offsets, then P_ji and P_ij in that order. The triple script uses the last entry for the outgoing edge. The runner verifies this dependency before running the triple test. The independent check_scc program constructs its own complete list directly, without reading the pair log.

The selected examples in the flag check are deterministic. The finite checks support the specified small domains. They do not extend the ranges of the published or project estimates. Historical computational and formal-verification claims in the older reports have not all been replayed. The new mathematical arguments are drafts for independent review.

