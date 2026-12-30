# A quadratic bound on cancellation order in products of linear matrix polynomials

Kareem Ibrahem · AARD project · 29 December 2026

[Read the paper](Cancellation-Order.pdf) · [LaTeX source](Cancellation-Order.tex) · [Reference implementation](overlap.py)

## Theorem 1

Let $V$ and $U$ be ordered products of $d$ factors of the form $zI+A_i(X)$ with homogeneous linear entries in $A_i$. The widths of the two products may differ. For a fixed $a$, at each cut $i$ take the gcd of the determinants of the first $i$ factors of $V$ and the last $d-i$ factors of $U$, evaluated at $X=a$ with $z$ formal. Let $r$ be the maximum degree of these gcds.

For a constant rectangular matrix $J$, any nonzero $VJ-JU$ has a nonzero coefficient in $Y$ of total degree at most

$$h=\min\{d,(r+1)^2\},\qquad X=a+Y.$$

Thus one linear system built from degrees zero through $h$ recovers **all** constant solutions. At overlap one, order four suffices at any length. At overlap zero, the equations hold exactly when they hold layer by layer.

The proof works over every field. The running time is polynomial in field operations for bounded $r$. Section 5 describes the additional regular point required for affine input. Section 6 gives examples requiring order $2r+1$ and a family with large overlap in every direction. A linear bound, unrestricted polynomial identity testing and the general deterministic Edmonds problem remain open in this paper.

## Reproduction

From this directory, use Bash, `diff`, and Python 3.10 or later with assertions enabled. All Python imports use the standard library or the local source files.

```sh
sha256sum -c SHA256SUMS
bash check.sh
```

| Script | What it checks | Expected output |
| --- | --- | --- |
| [test_overlap.py](test_overlap.py) | 300 square comparisons with full expansion, determinant checks, noncommuting exchanges, order-three examples and a cutoff test | [Transcript](overlap-results.txt) |
| [test_rectangular.py](test_rectangular.py) | 120 comparisons with full expansion using matrix units and a separate rank calculation for both orientations | [Transcript](rectangular-results.txt) |
| [test_wide.py](test_wide.py) | A length-80 example in 81 variables and the loss of its nonzero solution after changing layer 41 | [Transcript](wide-results.txt) |

The paper supplies a written proof. The scripts test finite instances. There is no Lean formalization of this theorem.

## Try the solver

The matrices below have widths two and one. The first coordinate of the left product agrees with the right product. The second does not.

```python
from overlap import solve

V = [[{(0, 0): 1, (1, 1): 2}], [{(0, 0): 3, (1, 1): 4}]]
U = [[{(0, 0): 1}], [{(0, 0): 3}]]
result = solve(V, U, [1], w=2, right=1)
assert result["overlap"] == [0, 0, 0]
assert result["order"] == 1
assert result["solutions"] == [{0: 1}]
```

Use `solve(V, U, a, w, p=0, cap=None, *, right=None)`. Each layer lists one sparse matrix per variable in the order of the coordinates of `a`. Use zero-based `(row, column)` keys. The term $zI$ is implicit. The left width is `w`, and the right width defaults to `w`. Supply integers or Python `Fraction` values. Use `p=0` for rational arithmetic or a prime modulus for arithmetic over a prime field, with all denominators invertible modulo that prime.

The `solutions` field contains a basis in row-major order, with index `i * right + j` for entry $(i,j)$. An empty list means only the zero matrix works. If the required order exceeds a supplied `cap`, the field is `None` and the test has returned no verdict.

## Rebuild the paper

Use pdfLaTeX with the packages in [style.tex](style.tex). The following commands leave the distributed PDF intact.

```sh
out=$(mktemp -d)
for pass in 1 2 3; do
    pdflatex -no-shell-escape -halt-on-error -output-directory="$out" Cancellation-Order.tex
done
printf '%s\n' "$out/Cancellation-Order.pdf"
```

The [collection build](../build-papers.sh) also includes this paper. The author statement appears on page 7.
