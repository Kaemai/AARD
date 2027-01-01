# Polynomial relations and the Anzis bound for overlapping windows

Kareem Ibrahem · AARD project · 31 December 2026

[Read the paper](Anzis-Polynomial-Relations.pdf) · [LaTeX source](Anzis-Polynomial-Relations.tex) · [Boundary check](testboundary.cpp)

## Theorems 1 through 4

For a set $S$ of $n$ starts, take the corresponding length-$n$ windows from a common sequence of independent uniform digits over $\mathbb F_q$. A prescription of length $0<p<n$ fixes the first $p-1$ digits to zero and the next digit to one. Write $p=0$ for the free sequence. The four results give sufficient conditions for the nonsingularity probability to satisfy

$$Q_p(S)\ge B_n=\prod_{i=1}^n(1-q^{-i}).$$

All four results allow every prime power and every prescription.

| Theorem | Starts | Sufficient size |
| --- | --- | --- |
| 1 | Minimum distance $g<n$ and $b=\lceil n/g\rceil$ | $n\ge 2^{18} b^6$ |
| 2 | Short arithmetic progressions with a common step and at most $b$ starts per interval of length $n$, under the spacing and block conditions in Section 1.1 | $n\ge 2^{26} b^{10}$ |
| 3 | Every distance between consecutive starts is at least $n-c$ | $n\ge 16c$ |
| 4 | Cutting at distances of at least $n$ leaves groups of at most $R$ starts each, with $R\ge2$ | $n\ge 2^{10}R^6$ |

Sections 2 and 3 count polynomial relations for [free starts](sparse.tex) and [prescribed prefixes](sparsep.tex). Section 4 adapts that count to [progression blocks](blocks.tex). Section 5 treats [boundary columns](boundary.tex). Sections 6 through 8 sum signed terms over several ranks in [independent groups](groups.tex).

Section 9 gives a dense family outside all four results. The [companion manuscript](../Anzis-Joint-Ranks/) handles the subfamily of repeated pairs by a joint rank calculation. The general Anzis inequality remains open in this work.

[Lean supplement](../Anzis-Overlaps-Lean/) · [Formal statements](../Anzis-Overlaps-Lean/Statement.lean) · [Build report](../Anzis-Overlaps-Lean/Lean-check.txt)

## Reproduction

Use Bash, `diff` and a C++17 compiler supporting `__int128` and GCC bit-counting builtins. The default compiler is `g++`. Set `CXX` to select another compiler.

```sh
sha256sum -c SHA256SUMS
bash check.sh
```

| Script | What it checks | Expected output |
| --- | --- | --- |
| [testboundary.cpp](testboundary.cpp) | 88 exact comparisons of direct binary boundary counts with Fourier sums, with and without projection, and vanishing of the rank-one weight | [Transcript](boundary.txt) |

The finite checks test identities at widths three through five. The [Lean proofs](../Anzis-Overlaps-Lean/Polynomial-Relations.md) establish relation counts and the comparison and equality criterion in Theorem 4 for groups of size at most two without a width threshold. The general versions of Theorems 1 through 4 remain outside the formalization.

## Rebuild the paper

Use pdfLaTeX with the packages in [style.tex](style.tex). The following commands leave the distributed PDF intact.

```sh
out=$(mktemp -d)
for pass in 1 2 3; do
    pdflatex -no-shell-escape -halt-on-error -output-directory="$out" Anzis-Polynomial-Relations.tex
done
printf '%s\n' "$out/Anzis-Polynomial-Relations.pdf"
```

The [collection build](../build-papers.sh) also includes this paper. The author statement appears on page 25.
