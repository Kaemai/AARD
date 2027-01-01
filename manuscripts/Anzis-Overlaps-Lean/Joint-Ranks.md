# Lean coverage of joint ranks

The definitions use the column-reversed matrices of Section 1. The window probabilities count original tapes. Local transition counts instead enumerate triples in a fixed frame. For $r$ pairs and two free digits there are $q^{4r-1}$ such tapes. The reduced enumeration in the manuscript uses $q^{3r}$ representatives.

The [direct formulas](Small-Widths.md) and [`through_six`](JointRemaining.lean#L12) verify every case of Theorem 1 through six rows. The stronger comparison [`sharp_through_six`](JointSharpMargin.lean#L87) gives a [sharp uniform excess over $B_3$](Small-Widths.md#a-sharp-margin-over-the-three-factor-benchmark) on exactly these eight cases. For larger widths, [the reductions](#remaining-work) specify the remaining assumptions.

## All widths and fields

| Manuscript | Lean result | Coverage |
| --- | --- | --- |
| Section 2 | [`corank_split`](JointRanks.lean#L75), [`corank_exception`](JointRanks.lean#L92) | Exact decomposition into the two marginal deficiencies and the row-space intersection. |
| Section 2 | [`sampled_moment`](JointMoment.lean#L206), [`marginal_moment`](JointMoment.lean#L222), [`stack_moment`](JointMoment.lean#L245), [`mismatch_bound`](JointException.lean#L37) | Exact first moments of the sizes of the left kernels and the uniform upper bound on the number of inputs where the intersection dimension differs from corank. |
| Section 2.1 | [`upperCount_eq`](JointDistribution.lean#L69), [`joint_rank_formula`](JointDistribution.lean#L90) | Exact joint counts of the two lists, the full stack and the prefix. The formal proof uses Möbius inversion on the product of four subspace lattices. It retains the actual subspaces and solves the affine systems by range membership and rank-nullity. The dimension-grouped Gaussian binomial expression is a separate simplification. |
| Sections 3 and 4 | [`graph_relation`](JointTrace.lean#L18), [`successive_traces`](JointTrace.lean#L31), [`trace_rewrite`](JointTrace.lean#L56), [`trace_fiber_bound`](JointTrace.lean#L78) | The algebraic identity in (1), the common offset in (6) given the stated coefficient relation and frame update, the trace rewrite, and at least $q(q-1)$ preimages per target when the trace of $h$ is nonzero. |
| Section 10 | [`complementary_minor`](JointMinor.lean#L71), [`triangular_mul_reciprocal`](JointToeplitz.lean#L35), [`reciprocal_involutive`](JointToeplitz.lean#L96), [`complementary_event`](JointDual.lean#L90), [`complementary_count`](JointDual.lean#L110) | A bijection of the actual successful tapes proves that Theorem 1(iii) above width two follows from Theorem 1(ii), for every finite field. |

## Additional direct arguments

In [JointBounds.lean](JointBounds.lean), [`two_exact`](JointBounds.lean#L129) gives $Q_0=Q_1=B_1$ at width two. At width three, [`three_exact`](JointCases.lean#L100) in [JointCases.lean](JointCases.lean) gives $Q_1=B_2$ by a bijection with $\mathrm{GL}_2(K)\times K^2$. Complementary minors give $Q_3=B_2$ at width four by [`four_exact`](JointCases.lean#L112). At width four [`four_two_bound`](JointFour.lean#L134) and [`four_two_strict`](JointFour.lean#L150) give $Q_2\ge B_2>B_4$ by an injection independent of the later state recursion.

To see the injection, fix the first, second and fourth positive digits $a,b,d$. After clearing the unit pivots the determinant has the form
$$u(u-av+E(c))-vw,\qquad E(c)=c(c+a^3-2ab).$$
Here $c$ is the third digit and $u,v,w$ determine the last three digits uniquely. For an invertible matrix with rows $(A,B),(C,D)$ and $B\ne0$, take $c=D$, $u=A$, $v=B$ and choose $w$ to preserve the determinant. If $B=0$, take $c=D$, $u=A$, $v=0$, $w=C$ unless $A+E(D)=0$. In that exceptional case use $c=0$ and $u=D$. The exceptional outputs are identifiable since a triangular invertible input has $D\ne0$. Recovering $D=u$ and $A=-E(u)$ gives the inverse on that branch.

## Numerical comparisons

In [JointCriterion.lean](JointCriterion.lean), [`success_cell`](JointCriterion.lean#L17) identifies nonsingularity with one cell of the joint rank distribution. The theorem [`prob_rank_formula`](JointCriterion.lean#L39) divides that exact count by $q^{4r-1}$. Thus [`even_control_iff`](JointCriterion.lean#L45) states the even-width probability estimate as a single integer count compared with a rational threshold.

The files [JointEven.lean](JointEven.lean) and [JointOdd.lean](JointOdd.lean) prove 19 strict comparisons for rational $q\ge3$ by clearing positive denominators and expanding in $q-3$. The file [JointBounds.lean](JointBounds.lean) handles the binary comparisons by rational arithmetic and assembles both ranges in [`evenBound_gt`](JointBounds.lean#L71) and [`oddBound_gt`](JointBounds.lean#L100). The polynomial signs and the two tail comparisons hold for the explicit expressions in these files.

## From random tapes to rank and trace tests

The degree thresholds and terminal tests on the original tape use $p=n-2$ over every finite field. Complementary minors handle $p=n-1$ at even widths.

### The four degree thresholds

For each residue $i$ modulo four, [`leastDegree`](JointExtremeDegrees.lean#L125) is the first index of that residue whose column lies in the span of the preceding columns. Write $d_i$ for these thresholds after $s$ pairs. A relation shifts by four, so the thresholds determine every subsequent rank in that prefix. In [`prefix_nullity`](JointExtremeProfile.lean#L24) and [`leastDegree_sum`](JointExtremeTail.lean#L31), Lean proves

$$n-\operatorname{rank}(A_n)=\sum_{i=0}^3\max\left(0,\left\lceil\frac{n-d_i}{4}\right\rceil\right),\qquad\sum_{i=0}^3 d_i=8s+6,$$

where $A_n$ is the prefix on the first $n$ columns. These identities come directly from the monomial columns of the original tape.

The proof of [`rectangular_rank_tail`](JointExtreme.lean#L60) uses the first moment of the size of a left kernel. Apply it at the two cutoffs $\max(0,2s-b)$ and $2s+b$. The theorem [`extreme_degree_bound`](JointExtremeTail.lean#L118) gives

$$\Pr\{\min_i(d_i-2s)<-b\ \text{or}\ \max_i(d_i-2s)>3+b\}\le \frac{2q^{-b}}{q-1}.$$

The retained prefixes are exactly those inside the interval. The result [`eleven_deficits`](JointExtremeAverage.lean#L27) puts the four deficits in $[3,8]$ with sum 22 at the eleven-pair cutoff. The inequality [`retained_average`](JointExtremeAverage.lean#L105) transfers a uniform lower bound for completion on retained prefixes to a lower bound for the full experiment.

### Coefficient extraction and pivot choices

* [`normalizedTapeEquiv`](JointCoeffTape.lean#L94) separates the $r-1$ divisor digits from the three lists of $r$ normalized coefficients. The count [`normalizedTape_count`](JointCoeffTape.lean#L101) proves that every normalized triple of lists has $q^{r-1}$ original tapes.
* For $1\le s<r$, [`tapeStep_count`](JointCoeffStep.lean#L122) counts the tapes giving each allowed current discrepancy matrix after the normalized prefix and offset are fixed. The multiplicity is $q^{r-1+3(r-s-1)}$.
* For $2\le s<r$, [`tape_joint_count`](JointCoeffEvent.lean#L63) counts arbitrary joint events on the discrepancy matrix and the next trace. The frame data are fixed before the current draw. A single offset works for every event. The calculation uses [`graph_affine_trace`](JointCoeffSlope.lean#L87) and [`graph_successive`](JointCoeffSlope.lean#L99). The lemmas [`trace_fiber_uniform`](JointCoeffLaw.lean#L58) and [`trace_fiber_scalar`](JointCoeffLaw.lean#L83) handle the two cases with vanishing quadratic coefficient.
* In the normalized frame, [`pivot_table`](JointPivot.lean#L69) and [`pivot_cell`](JointPivot.lean#L82) give the six choices of pivot pair for each of the six column orders. These are finite counts on the fixed-trace fiber. In the corresponding conditional experiments, [`gain2110_exact`](JointPivot.lean#L122), [`gain1111_exact`](JointPivot2121.lean#L23) and [`gain2121_bound`](JointPivot2121.lean#L120) verify the indicated local gain calculations. In particular the last gain is at least $q^{-4}$ above $1-q^{-1}-q^{-2}$.

### End conditions on the original tape

At even width, [`even_terminal_iff`](JointExtremeTerminal.lean#L49) identifies nonsingularity with sorted centered degrees $(0,1,2,3)$. At odd width the prefix must have a one-dimensional kernel. By [`odd_prefix_iff`](JointExtremeTerminal.lean#L85) this occurs precisely at the sorted profiles

$$(0,1,2,3),\quad(-1,1,2,4),\quad(-2,1,3,4),\quad(-3,2,3,4).$$

For $s\ge1$, fix the first $4s-1$ digits of the width-$2s+1$ experiment. Choose a nonzero prefix kernel vector $v$, whose existence is proved in [`odd_witness`](JointOddLast.lean#L69). The theorem [`odd_last_payoff`](JointOddLastPayoff.lean#L51) counts all continuations by the three remaining digits.

| Prefix and witness | Conditional probability |
| --- | --- |
| Ineligible profile | $0$ |
| Eligible, with $v_0$ or $v_1$ nonzero | $1-q^{-1}$ |
| Eligible, with $v_0=v_1=0$ | $1$ if the last test with the three new digits set to zero detects $v$, otherwise $0$ |

In the last case the first test forces $v_2=0$, so the result is independent of all three fresh digits. The theorem [`odd_probability`](JointOddLastPayoff.lean#L96) expresses the full success probability as the average of this score over prefixes. Its value is independent of the chosen witness.

For the separate marked-line calculation, [`terminal_payoff`](JointTerminalPayoff.lean#L41) handles a fixed shortest vector and covector. The lemmas [`terminal_vector_count`](JointTerminalCounts.lean#L20), [`terminal_covector_count`](JointTerminalCounts.lean#L43), [`terminal_line_count`](JointTerminalCounts.lean#L51), [`terminal_dual_line_count`](JointTerminalCounts.lean#L73), [`terminal_one_scale`](JointTerminalScales.lean#L30), [`terminal_two_scales`](JointTerminalScales.lean#L52) and [`terminal_full_aligned`](JointTerminalScales.lean#L78) give the evaluation, line and scale counts used in Section 9.

## Remaining work

The implication [`paired_of_remaining`](Verification.lean#L38) reduces the all-width theorem to four explicitly stated hypotheses. The exact counts [`five_control`](JointFiveBounds.lean#L37) and [`six_control`](JointSixBounds.lean#L45) have removed the first case of each original control. The one-free-digit comparison follows from the odd comparison by [`odd_iff_oneFree`](JointBounds.lean#L157).

| Hypothesis | Cases still needed |
| --- | --- |
| [`EvenRemaining`](JointRemaining.lean#L26) | $p=n-2$ and $n=2r$ with $4\le r\le9$ for $q=2$ or $4\le r\le11$ for $q\ge3$. |
| [`OddRemaining`](JointRemaining.lean#L31) | $p=n-2$ and $n=2u+1$ with $3\le u\le7$ for every field. |
| [`EvenContinuation`](JointExtremeControls.lean#L30) | On every retained prefix, bound success over the final eight pairs for $q=2$ or eleven pairs for $q\ge3$. These use 32 or 44 fresh digits. |
| [`OddContinuation`](JointExtremeControls.lean#L40) | On every retained prefix, bound success over the final seven pairs and one row. These use 31 fresh digits. |

The number of remaining steps is fixed in each continuation. The prefix lengths are unbounded. To use the paper's strategy, one still has to prove that the evolving frame carries the required rank, line and trace information through each update, supply the remaining state estimates including state 2211, and certify that the recursions achieve the lower bounds for every allowed history. Lean checks the numerical signs separately. The four hypotheses are sufficient conditions and are never added as axioms.
