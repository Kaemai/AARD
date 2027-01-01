# Joint ranks of repeated pairs in Jacobi–Trudi matrices over finite fields

Kareem Ibrahem · AARD project · 31 December 2026

[Read the paper](Anzis-Joint-Ranks.pdf) · [LaTeX source](Anzis-Joint-Ranks.tex) · [Binary joint distributions](Anzis-Binary-Joint-Ranks.csv)

## Theorem 1

Take the first $n$ starts in $0,1,4,5,8,9,\ldots$ and form windows of width $n$ from a common sequence of independent uniform digits over $\mathbb F_q$. A positive prescription $p<n$ fixes the first $p-1$ digits to zero and the next digit to one. At $p=0$ the sequence is free. Write $Q_p$ for the probability of full rank and $B_j=\prod_{i=1}^j(1-q^{-i})$.

| Width | Prescription | Comparison over every finite field |
| --- | --- | --- |
| Even $n\ge2$ | $p=n-2$ | $Q_p>B_{\min(n,6)}$ |
| Odd $n\ge3$ | $p=n-2$ | $Q_p>B_{\min(n,5)}$ |
| Even $n\ge4$ | $p=n-1$ | $Q_p>B_{\min(n-1,5)}$ |
| $n=2$ | $p=1$ | $Q_1=B_1$ |

Each case gives $Q_p>B_n$. Section 2 counts the ranks of two row spaces, their sum and the prefix before the last row. The proof uses the fixed residues of the two coefficient lists under a shift by four. Section 11 describes what remains open when the lengths of the runs vary.

The [weighted extension identity](../Anzis-Weighted-Extensions/) relates the last row to rank loss in the prefix. The [polynomial relations paper](../Anzis-Polynomial-Relations/) explains why the long repeated pairs lie outside its four sufficient conditions. The general Anzis inequality remains open here.

[Lean supplement](../Anzis-Overlaps-Lean/) · [Formal statements](../Anzis-Overlaps-Lean/Statement.lean) · [Build report](../Anzis-Overlaps-Lean/Lean-check.txt)

## Reproduction

From this directory, use Bash and Python 3.10 or later with assertions enabled. All Python imports use the standard library or local files.

```sh
sha256sum -c SHA256SUMS
bash check.sh
```

| Script | What it checks | Expected output |
| --- | --- | --- |
| [polynomial.py](polynomial.py) | Integer coefficient comparisons at even widths for $q\ge3$ | [Transcript](polynomial.txt) |
| [simple.py](simple.py) with `--wide` | Binary lower bounds using four extra bits of information about the pivots | [Transcript](simple.txt) |
| [terminal.py](terminal.py) | Binary terminal row at odd widths | [Transcript](terminal.txt) |
| [odd.py](odd.py) | Odd widths for $q\ge3$ by polynomial arithmetic | [Transcript](odd.txt) |
| [bound.py](bound.py) | A second binary recursion that retains the matrix modulo scalars | [Transcript](bound.txt) |
| [tablecheck.py](tablecheck.py) | Marked transitions and unmarked marginals for $q=3,4,5,7$ | [Transcript](tablecheck.txt) |
| [summary.py](summary.py) | Exact rank and intersection counts and the weighted extension identity | [Transcript](summary.txt) |
| [recheck.py](recheck.py) | First moments, direct elimination and complementary minors | [Transcript](recheck.txt) |

The written proof uses the finite comparisons in Sections 7 through 9. The separate distribution tables illustrate the result. The [Lean proofs](../Anzis-Overlaps-Lean/Joint-Ranks.md) establish every comparison in Theorem 1 through width six over every finite field. The [exact five- and six-row probabilities](../Anzis-Overlaps-Lean/Small-Widths.md) include the dependence on the number of roots of $x^2+1$ at width six in odd characteristic. For all eight cases of Theorem 1 through width six, the [sharp lower bound](../Anzis-Overlaps-Lean/Small-Widths.md#a-sharp-margin-over-the-three-factor-benchmark) is $B_3+\frac{11}{9}q^{-4}(1-q^{-1})$. Equality holds only at $(q,n,p)=(3,6,4)$. The supplement also proves the extreme-degree bound, the conditional trace count and the last-row law. The [remaining Lean obligations](../Anzis-Overlaps-Lean/Joint-Ranks.md#remaining-work) concern widths seven and higher.

## Reproduce the binary distributions

For $r=1,\ldots,10$ the [raw counts](joint.csv) group $2^{3r}$ normalized inputs by four ranks. Each input represents $2^{r-1}$ original tapes. The [expanded table](Anzis-Binary-Joint-Ranks.csv) also gives the intersection dimension, corank, dependence of the last row and the probability of each outcome. The default check compares all 477 rows against the raw counts.

To regenerate the counts from scratch with [histogram.cpp](histogram.cpp), use g++ with C++17 and OpenMP support. This also runs the default checks.

```sh
bash check.sh --enumerate
```

At width 20 the full-rank count is 352,939,136 out of 1,073,741,824 normalized inputs. Both row spaces have dimension ten for 1,072,431,260 inputs. Their intersection accounts for the difference.

## Rebuild the paper

Use pdfLaTeX with the packages in [style.tex](style.tex). The following commands leave the distributed PDF intact.

```sh
out=$(mktemp -d)
for pass in 1 2 3; do
    pdflatex -no-shell-escape -halt-on-error -output-directory="$out" Anzis-Joint-Ranks.tex
done
printf '%s\n' "$out/Anzis-Joint-Ranks.pdf"
```

The [collection build](../build-papers.sh) also includes this paper. The author statement appears on page 16.
