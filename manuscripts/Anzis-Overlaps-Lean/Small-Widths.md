# Exact probabilities at widths five and six and a sharp bound through width six

Kareem Ibrahem · AARD project · 31 December 2026

[Joint rank manuscript](../Anzis-Joint-Ranks/Anzis-Joint-Ranks.pdf) · [Lean coverage](Joint-Ranks.md) · [Verification](Verification.lean)

Write $t=1/q$ and use the first $n$ starts in $0,1,4,5,8,9,\ldots$. The subscript on $Q_p$ is the length of the prescription. In Lean, `prob K n b d` uses the number $b=n-p$ of free entries in the first row and the number $d$ of independent positive coefficients. These formulas concern the prescribed windows in Theorem 1.

## Five rows and the complementary six-row case

The theorems [`five_exact`](JointFiveBounds.lean#L10) and [`six_one_exact`](JointFiveBounds.lean#L20) give

$$Q_3(0,1,4,5,8)=Q_5(0,1,4,5,8,9)=1-t-t^2+3t^4-2t^5.$$

For $q\ge3$ this exceeds the paper's odd-width lower estimate at two pairs by exactly $q^{-4}$. The binary estimate $3/8$ is exact. See [`five_slack`](JointFiveBounds.lean#L26).

The proof clears two unit pivots. With $a,b,c,d$ the first four positive coefficients, a triangular change of the remaining digits gives the smaller determinant

$$\begin{vmatrix} u&v&b\\ w&z&c\\ j&i&f \end{vmatrix},\qquad
z=u-av+c(c+a^3-2ab),\qquad f=u+(d-ca)b+c^2.$$

The variables $u,v,w,i,j$ are independent uniform digits. One other digit is unused. The proof of [`five_count`](JointFive.lean#L211) transports the entire sum over the original ten digits by a bijection.

* When $(b,c)\ne(0,0)$, exactly $q$ of the $q^3$ triples $(v,u,w)$ make both coefficients of the last two fresh digits vanish. In that event the determinant vanishes. On the remaining triples the last row succeeds with probability $1-t$. The resulting conditional probability is $(1-t^2)(1-t)$.
* When $b=c=0$, the determinant is $u(u(u-av)-vw)$. One must have $u\ne0$. If $v=0$, every $w$ works. Otherwise one $w$ fails. This gives $(1-t)(1-t+t^2)$.

Averaging with weights $1-t^2$ and $t^2$ gives the asserted expression. The complementary-minor bijection [`prob_complementary`](JointCases.lean#L50) proves the six-row identity with one free digit.

## Six rows with two free digits

Let $M$ be the number of roots of $x^2+1=0$ in the ground field. The theorem [`six_exact`](JointSixExact.lean#L97) proves the following formula for $Q_4(0,1,4,5,8,9)$ over every finite field.

$$
\begin{cases}
1-t-t^2+4t^4-4t^5+t^6, & \mathrm{char}(K)=2,\\
1-t-t^2+3t^4-4t^5+4t^6-2t^7+M(t^6-t^7), & \mathrm{char}(K)\ne2.
\end{cases}
$$

In particular [`six_binary`](JointSixBounds.lean#L10) gives $25/64$. A common lower bound from [`six_uniform`](JointSixBounds.lean#L19) is $1-t-t^2+2t^4-t^6$. For $q\ge3$ the difference between this lower bound and the paper's three-pair estimate is $t^4(1-t)(2-t)>0$. The binary case uses the exact value. This proves [`six_control`](JointSixBounds.lean#L45) and the strict comparison [`six_strict`](JointSixBounds.lean#L64).

### Counting the branches

Start with eleven independent positive coefficients. The proof of [`six_sum`](JointSixTape.lean#L133) clears the two prescribed pivots and makes an invertible change of variables. Write $a,b,c,d$ for the first four digits. One digit drops out. For fixed $a,b,c,d$, [`sixCount`](JointSixBase.lean#L34) counts the successful choices of the other six. Put $L=q^6-q^5-q^4$ and $D=b^2-ac$.

| Case | Successful choices | Lean result |
| --- | --- | --- |
| $a=b=c=0$ | $q^6-q^5$ | [`six_zero`](JointSixSingular.lean#L38) |
| $a=b=0$, $c\ne0$ | $L-q^4+2q^3$ | [`six_same`](JointSixSingular.lean#L87) |
| $a\ne0$, $D=0$ | $L-q^4+3q^3-q^2$ | [`six_rank_one_exact`](JointSixRankOne.lean#L216) |
| $a=0$, $D\ne0$ | $L+q^3$, plus $q^3$ if the characteristic is two and $c\ne0$ | [`six_zero_regular`](JointSixZeroRegular.lean#L78) |
| $a\ne0$, $D\ne0$ | $L+q^3$, plus $q^2$ if $a^2\ne2b$ and $a^3-2ab+2c\ne0$ | [`six_nz_exact`](JointSixNZ.lean#L106) |

For $D\ne0$, a Schur complement reduces the innermost count to $q^3-q^2-q+q\mathbf1_{\theta=0}$ by [`six_regular_inner`](JointSixRegular.lean#L23). The offset $\theta$ is affine in $w$. When $a\ne0$ the slope vanishes at one value of $v$. The factorization [`six_critical_factor`](JointSixNZ.lean#L27) at this value leaves two possible roots in $u$. They coincide precisely on the exceptional loci in the last row of the table.

Over an odd field the exclusions $c=b^2/a$ and $c=ab-a^3/2$ can coincide. For fixed $a\ne0$ the change of variable $x=2b/a^2-1$ is bijective. The two exclusions coincide precisely at $x^2+1=0$. The theorem [`six_extra_sum`](JointSixRoots.lean#L79) counts the overlap once and explains the term involving $M$. The proof in characteristic two counts its two branches separately.

## A sharp margin over the three-factor benchmark

Across **all eight cases** of Theorem 1 at widths two through six, the best constant $C$ independent of the field in

$$Q_p\ge B_3+C\,t^4(1-t)$$

is $C=11/9$. The result [`sharp_through_six`](JointSharpMargin.lean#L87) gives strict inequality in seven cases. In the eighth, $(n,p)=(6,4)$, equality holds exactly when $q=3$.

Write $m=t^4(1-t)$ and $R=(Q_p-B_3)/m$. The following table groups the eight comparisons by the counts used to prove them.

| $(n,p)$ | Normalized excess $R$ |
| --- | --- |
| $(2,0),(2,1),(3,1),(4,2),(4,3)$ | At least $(1-t^2)/t\ge 3/2$, since $Q_p\ge B_2$ |
| $(5,3),(6,5)$ | $2-t\ge 3/2$ |
| $(6,4)$ in characteristic two | $3-2t\ge2$ |
| $(6,4)$ in odd characteristic | $1+(1-t)(1-2t)+Mt^2$ |

In the last row, $q\ge4$ gives $(1-t)(1-2t)\ge 3/8$, so the ratio is strictly above $11/9$. The proof [`six_nonternary`](JointSharpMargin.lean#L50) handles both characteristics. Over the field of order three, every nonzero square is one. Hence $M=0$ and [`six_ternary`](JointSharpMargin.lean#L15) gives equality. The values in the enumeration below reduce to

$$Q_4=\frac{1270}{2187},\qquad B_3=\frac{416}{729},\qquad
Q_4-B_3=\frac{22}{2187}=\frac{11}{9}\cdot\frac{2}{243}.$$

This single instance rules out any larger constant for the eight cases.

### Derivation from the exact formulas

For the starts above and $(n,p)=(5,3),(6,5),(6,4)$, the theorem [`common_three_margin`](JointMargins.lean#L35) gives

$$Q_p-B_3\ge t^4(1-t)>0.$$

Indeed $B_3=1-t-t^2+t^4+t^5-t^6$. For $(5,3)$ and $(6,5)$ the difference is exactly $t^4(1-t)(2-t)$ by [`five_over_three`](JointMargins.lean#L16) and complementary minors. For $(6,4)$, subtracting $B_3$ from the uniform lower bound gives $t^4(1-t)$ by [`six_over_three`](JointMargins.lean#L25). This estimate includes the fields where the arithmetic correction vanishes.

## Boundary of the result

Theorem [`through_six`](JointRemaining.lean#L12) collects all comparisons of Theorem 1 at widths two through six. It uses no stochastic control hypotheses. The general repeated-pair proof still needs [the estimates at the remaining widths](Joint-Ranks.md#remaining-work). The sharp margin above is specific to the listed cases. The unrestricted Anzis inequality remains open here.

## Independent enumeration

The optional [C++ check](small_widths.cpp) fills each original tape and uses Gaussian elimination on the full matrix. It uses the field with four elements in the basis $1,x$ modulo $x^2+x+1$. The first two probability columns use $q^{10}$ tapes each. The last uses $q^{11}$.

| $q$ | Width five, $p=3$ | Width six, $p=5$ | Width six, $p=4$ |
| ---: | ---: | ---: | ---: |
| 2 | 384 / 1,024 | 384 / 1,024 | 800 / 2,048 |
| 3 | 34,506 / 59,049 | 34,506 / 59,049 | 102,870 / 177,147 |
| 4 | 731,136 / 1,048,576 | 731,136 / 1,048,576 | 2,933,760 / 4,194,304 |
| 5 | 7,462,500 / 9,765,625 | 7,462,500 / 9,765,625 | 37,297,500 / 48,828,125 |

To reproduce the [transcript](small_widths.txt), run these commands in the supplement directory.

```sh
out=$(mktemp -d)
g++ -std=c++17 -O3 small_widths.cpp -o "$out/small_widths"
"$out/small_widths" > "$out/results"
diff -u small_widths.txt "$out/results"
```

This independent comparison uses 74,950,172 matrices. The Lean proofs require no enumeration.
