# Weighted dependent extensions of Jacobi–Trudi windows

Kareem Ibrahem · AARD project · 31 December 2026

[Read the paper](Anzis-Weighted-Extensions.pdf) · [LaTeX source](Anzis-Weighted-Extensions.tex) · [Endpoint calculator](check.py)

## Theorem 1

Take $k\ge2$ windows of width $k$ with increasing starts beginning at zero. The digits are independent and uniform over $\mathbb F_q$, except that a prescription of length $0<p<k$ fixes the first $p$ digits to $0,\ldots,0,1$. Set $p=0$ for a free sequence. Let $C$ contain the first $k-1$ rows, $Y$ the last row and $\delta$ the distance from the penultimate start to the last. Write $\mu=k-1-\operatorname{rank}C$, $P=\Pr(\mu=0)$ and $t=1/q$.

Count all representations of the last row on deficient histories by setting

$$J=\mathbb E\left[q^\mu\mathbf 1_{\{\mu>0,\ Y\in\operatorname{rowspan}C\}}\right].$$

The full-rank probability $Q$ satisfies

$$Q=P-t+J,\qquad J\ge\max\{0,t(1-P)-t^{1+\min(k-p,\delta)}\}.$$

The Anzis bound $Q\ge B_k=\prod_{a=1}^k(1-t^a)$ is equivalent to $J\ge B_k-P+t$. A second lower bound from shifted relations is sharp on consecutive starts. Sections 3, 6 and 7 prove the comparison for sufficiently spaced singleton tails, wide arrays completed by independent groups of one or two rows, and sufficiently coarse common lattices. The general conjecture remains open in this paper.

The companion manuscripts [Polynomial relations](../Anzis-Polynomial-Relations/) and [Joint ranks](../Anzis-Joint-Ranks/) treat other classes of overlapping windows.

[Lean supplement](../Anzis-Overlaps-Lean/) · [Formal statements](../Anzis-Overlaps-Lean/Statement.lean) · [Build report](../Anzis-Overlaps-Lean/Lean-check.txt)

## Reproduction

From this directory, use Bash, `diff`, and Python 3.10 or later with assertions enabled. All Python imports use the standard library or local source files.

```sh
sha256sum -c SHA256SUMS
bash check.sh
```

| Script | What it checks | Expected output |
| --- | --- | --- |
| [endpoint.py](endpoint.py) | Weighted and sequential counts for 824 binary configurations and shorter-distance estimates through $v=9$ | [Transcript](endpoint.txt) |
| [moments.py](moments.py) | Direct rank and subspace counts in 429 cases, 45 wide arrays and two examples with five adverse deletions | [Transcript](moments.txt) |
| [tracecheck.py](tracecheck.py) | Six trace-conditioned examples with uniform proper projections | [Transcript](tracecheck.txt) |
| [check.py](check.py) | Exact values of both endpoint bounds in two examples | [Transcript](examples.txt) |

The scripts test finite instances. The [Lean proofs](../Anzis-Overlaps-Lean/Weighted-Extensions.md) establish Theorems 1 and 6, the consecutive case, and the positive-prescription cases of Theorem 8 and Corollary 9. They also express $Q-B_k$ as a sum over successive insertions. Its sign for general starts remains open.

## Try the calculator

Supply the prime power $q$, the prescription length $p$ and the complete list of starts. Use `--prefix` for the exact probability that the first $k-1$ rows have full row rank. Without it the program reports a sufficient threshold for $P$.

```sh
python3 check.py 2 2 0 2 3 6 7 --prefix 41/64
python3 check.py 2 0 0 1 2 3 4 --prefix 3/4
```

The first call returns `UNDECIDED`. Example 2 gives $Q=5/16>B_5$ by enumeration, although both endpoint bounds fall short of the required value of $J$. The second call returns `CERTIFIED` and gives the exact probability $Q=1/2$ for consecutive starts.

## Rebuild the paper

Use pdfLaTeX with the packages in [style.tex](style.tex). The following commands leave the distributed PDF intact.

```sh
out=$(mktemp -d)
for pass in 1 2 3; do
    pdflatex -no-shell-escape -halt-on-error -output-directory="$out" Anzis-Weighted-Extensions.tex
done
printf '%s\n' "$out/Anzis-Weighted-Extensions.pdf"
```

The [collection build](../build-papers.sh) also includes this paper. The author statement appears on page 14.
