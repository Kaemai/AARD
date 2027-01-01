# Weighted dependent extensions

## What Lean proves

The central endpoint estimate is proved from the prescribed finite tape over an arbitrary finite field. The square theorem requires the old starts to form a finite set $S$ with $\#S+1=k$ and every old start to lie at least $\delta>0$ before the new start $y$. It allows any $p<k$. For nonempty $S$, taking $\delta=y-\max S$ gives Theorem 1. The common experiment uses $y+k$ uniform digits, of which the first $p$ are overwritten by the prescription. This adds the same multiplicity to every outcome. The new row has index `none` and the old rows have indices `some i`. Full rank is linear independence of the rows.

| Lean result in `Anzis.Weighted` | Content |
| --- | --- |
| [`weighted_identity`](WeightedIdentity.lean#L126) | The exact law $Q=P-t^{k-\#S}+J$ for rectangular insertion with $p\le y$. |
| [`insertion_loss`](WeightedEndpoint.lean#L105) | The insertion loss is at most $t^{1+\min(k-p,\delta)}-t^{k+1}$. |
| [`endpoint`](WeightedMain.lean#L15) | The rectangular lower bound for $J$ retains the additional $+t^{k+1}$ inside the maximum. |
| [`theorem1`](WeightedMain.lean#L27) | The identity, the published lower bound, and the equivalence between $Q\ge B_k$ and $J\ge B_k-P+t$ for squares. |

The full quantitative bound (1) of Theorem 6 is proved in [`theorem6`](WeightedShiftBound.lean#L67). The finite sets [`partners`](WeightedLabels.lean#L12) and [`earlier`](WeightedLabels.lean#L15) are the paper's $T_i$ and free earlier starts respectively. Since each member of $T_i$ lies strictly below $i$, its translate lies strictly below $y$. Thus testing membership in $S$ gives exactly the same set as testing membership in $S\cup\{y\}$. Their intersection counts $b_i$. The formal proof packs the monic relations into the old kernel by translating with a fixed monic relation at each occupied top. This allows every leading coefficient at the cutoff and every nonzero leading coefficient above it. The two disjoint families in [`shifted_cost`](WeightedShift.lean#L73) and [`free_cost`](WeightedFree.lean#L55) give the two terms in $w_i$.

The positivity assertion in the same theorem has a short separate proof.

* [`zero_pair`](WeightedPositive.lean#L44) proves $J\ge q t^{k+\min(k,y-i)}$ whenever $i\in S$ and $p\le i<y$. It forces both rows to vanish and counts each shared digit only once.
* [`positive_iff`](WeightedPositive.lean#L90) proves $J>0$ exactly when some old start lies at or beyond $p$. Otherwise the prescribed pivots make the old rows independent.

The square equality $J=t^2$ from Section 4.1 is proved in [`consecutive_square`](WeightedSharp.lean#L152). Its rectangular form [`consecutive`](WeightedSharp.lean#L123) gives $J=t^{k-m}$ for old starts $0,\ldots,m$, new start $m+1$, $p\le m$ and $m+1\le k$. The proof uses a direct count. When the new row is dependent, commuting two sums gives one more zero output for every old relation. A nonzero relation can then be shifted until it reaches the last old start. Counting all such terminal monic relations gives the matching upper bound.

The induction in [`run_probability`](WeightedRunLaw.lean#L79) proves the exact full-rank probability $1-t^{k-y}$ for starts $0,\ldots,y$ and $p\le y\le k$. The theorem [`run_square`](WeightedRunLaw.lean#L107) gives $P=1-t^2$, $Q=1-t$ and $J=t^2$ simultaneously under the hypotheses of Section 4.1.

The exact law counts the fibers of the linear map from coefficients to the represented row. Each fixed coefficient vector has cost $t^k$ by triangularity. The endpoint proof sums over **all nonzero** right-kernel vectors, introducing a factor of $q-1$ on each projective line. It uses the leading free digit and the distinct feasible exponents in Section 2.3. The last term in the finite geometric sum yields the small improvement.

## Wide cores and independent completions

For $h$ starts including zero and $0<p<k$ with $2h\le k$, [`prescribed_wide`](WideCore.lean) proves the strict comparison $P_h>B_k/B_{k-h}$ over every finite field. In [Completion.lean](Completion.lean), [`core_transfer`](Completion.lean#L30) passes any such comparison to a square completion. Each new group samples one or two rows from its own independent tape. The theorem [`completed_wide`](Completion.lean#L46) gives $Q>B_k$ in this experiment. These are the positive-prescription cases of Theorem 8 and Corollary 9.

In [Separated.lean](Separated.lean), [`separated_step`](Separated.lean#L86) gives the exact factor for a new independent row, even if earlier rows overlap. For a square beginning at zero with successive gaps at least $k$, [`separated_square`](Separated.lean#L198) gives $Q=B_k$ for $p=0$ and $Q=B_{k-1}$ for $0<p<k$.

## A criterion allowing cancellation

Order the starts of a square. At the insertion of $y$, let $T_y$ be the set of earlier starts, $e_y=k-|T_y|$, and $P_y$ the probability that the earlier rows are independent. Let $J_y$ denote the weighted contribution of deficient histories at this insertion. Define $g_y=t^{e_y}$ for $y<p$ and $g_y=J_y-t^{e_y}(1-P_y)$ otherwise.

The identity [`aggregate`](Aggregation.lean#L59) in [Aggregation.lean](Aggregation.lean) specializes to

$$Q-B_k=\sum_y B_{e_y-1}g_y.$$

The theorem [`square_iff_sum`](Aggregation.lean#L82) gives the equivalent sign condition. The proof telescopes the prefix success probabilities multiplied by the independent completion factors. The theorem [`combined_sufficient`](Aggregation.lean#L126) gives a sufficient test by replacing each gain with the stronger of the endpoint estimate and the available shifted estimates. Neither proof requires every insertion to have nonnegative gain.

## Scope

The refined degree estimate in Proposition 3, the singleton tails in Theorems 4 and 5, the full free case of Theorem 8 and Corollary 9, the common lattice result in Theorem 10 and the sequential coupling remain outside this formalization. For arbitrary starts, the sign required by [`square_iff_sum`](Aggregation.lean#L82) remains open.
