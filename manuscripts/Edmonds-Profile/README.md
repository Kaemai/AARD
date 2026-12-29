# Commutative rank via balanced bases of response spaces

Kareem Ibrahem | 28 December 2026 | Revised research manuscript

Read Edmonds-Profile.pdf for the mathematical claims. Section 2 compares the input classes and cost models. Sections 9 and 10 give the irreducible examples and exact comparison. Section 11 treats simultaneous matrix-response evaluations. Section 12 contains the application comparison. The standalone paper Edmonds-Comparison.pdf shares the same applications.tex source and is included in this package.

## Quick independent evaluation

From the extracted project root, run the following commands with Python 3.10 or later.

```sh
sha256sum -c SHA256SUMS
python3 -B experiments/audit.py
bash check_all.sh
```

The independent checker uses only the Python standard library and the supplied certificate_F5.json. It reconstructs the 64-state wiring, checks the seed and first jet ranks, verifies the projection and 97,920 scalar coefficient equations, then tests rejection of an altered certificate. This is the example with eight gains, four active copies and four feedback copies. It has formal dimension 33.

The alphabet comparison uses a different 64-state system with formal dimension 64 for the single input. Each CSV lists one regular setting per row, with eight gains from left to right. The interleaved gain sequence is printed in the paper and in interleave_results.txt. In design_F4_interleaved.csv the integer a+2b denotes a+bX modulo X²+X+1 over the field of two elements. In design_F9_grouped.csv the integer a+3b denotes a+bX modulo X²+1 over the field of three elements. Neither CSV should be interpreted as an integer experiment.

| Script in experiments | Exact comparison |
| --- | --- |
| jets.py | For each of 500 seeded systems, compare three gap decisions to direct formal expansion. Exhaust 4,096 binary systems for two directions. Check the growing family over three fields. |
| field_design.py | Compare the grouped formula with masked finite polynomial functions on 4,428 triples. Construct 1,032 designs and check by solving the original equations. |
| interleave.py | Compare grouped, cyclic and chosen assignments, with common and separately chosen settings. Check 144 other assignments. |
| separated.py | Build the two-phase family, check distinct prefix classes, verify finite ranks, and directly solve the first two full designs. |
| export_example.py | Regenerate the F5 identity and F9 table and compare them with the archived examples. |
| audit.py | Verify the F5 example and the tamper check without importing the discovery procedure. |

The two supporting modules check_feedback.py and check_drives.py supply field arithmetic, original systems and a separate function-rank calculation. The suite runs the six listed scripts and the three earlier checks. In each case it compares the output with the saved transcript. All reported counts are finite checks. The general proofs are in the two PDFs.

## Profile reduction and additional criterion

The earlier response algorithm used a separate visibility phase. The main reduction here begins with the zero space, balances the selected coordinate rows, and interpolates only over labels that cross a chosen threshold. The original logarithmic-excess and bounded-exception regimes follow at threshold one. The author can use that result independently of the two Matoya preprints. The higher thresholds and the polynomial corollary in Section 11 invoke external bounded-coefficient-rank results. The determinant-query reductions are proved in the manuscript.

The additional criterion tests a supplied direction by constructing Hasse coefficients and solving for polynomial multipliers. A failed test concerns only that direction and gap budget. The cost of the original algorithm depends on the response spaces encountered at the chosen pivots. Neither a bound polynomial in the unrestricted input size nor a uniform fixed-parameter bound in the coefficient rank is claimed. This package includes small-instance test programs. It does not contain an implementation of Matoya's algorithms.

## Reproduce the finite checks

Use Bash, diff and Python 3.10 or later. No third-party Python modules are needed. Run from the extracted directory.

```sh
bash check_all.sh
```

The script compares fresh output against each saved transcript. The three original tests use prime fields. The application tests also use extension fields.

* check_profile.py enumerates coordinate bases, all covers and updates of optimal lower bases. It checks both the threshold formula and its monotonicity against direct vector counts.
* check_family.py tests the six specified word pencils over the fields of orders 2, 3 and 5. The cases called mixed here are small profiles with one triple and one double letter. They differ from the asymptotic mixed family used for the growth estimate in Section 10.
* check_reduction.py checks the two thresholds against independent homogeneous expansions. It uses a shortest-path determinant test at threshold one and tiny exhaustive interpolation at threshold two. The 40 full-response tests use a regular grid and independent coefficient recursion. They check the trace formula numerically at regular pairs. They do not run the external fixed-rank program.

## Rebuild the Lean components

Use Lean 4.19.0 and Mathlib v4.19.0. The Lake manifest fixes the dependency revisions. Install Elan, Git, Bash and Python 3. On a networked machine the following command obtains the dependencies and compiles the local modules.

```sh
bash verify.sh
```

Alternatively, put the specified Lean binary on PATH and use a local Mathlib checkout with compiled dependencies.

```sh
MATHLIB_DIR=/absolute/path/to/mathlib4 bash verify.sh
```

The script compiles each local file in a fresh temporary directory with warnings treated as errors. It checks the new axiom reports against the standard allowed set. Lean-check.txt is a transcript only. The two original modules are retained, with two helper lemmas in Verification.lean made public for Hybrid.lean. Profile.lean, Hybrid.lean and Difference.lean contain the additional checked components.

Sections 12 and 13 give the exact scope. Calibration.lean checks certificate soundness and the response consequence under supplied identities and invertibility. The jet theorem, degree bound, exact field formula and unbounded reassignment family are written proofs. In particular the threshold formulas are hypotheses of the monotonicity theorem. The exchange algorithm establishing them, the separation proof, field simulation, complexity bounds and the complete algorithm are manuscript arguments. The external Lean projects are not imported or verified by this script.

## Rebuild the paper

With TeX Live and the packages used in style.tex, run the following commands.

```sh
pdflatex -halt-on-error Edmonds-Profile.tex
pdflatex -halt-on-error Edmonds-Profile.tex
pdflatex -halt-on-error Edmonds-Comparison.tex
pdflatex -halt-on-error Edmonds-Comparison.tex
```

On systems with GNU coreutils, run `sha256sum -c SHA256SUMS` before rebuilding to check the packaged files.
