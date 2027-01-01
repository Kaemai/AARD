# Lean coverage of joint ranks

The definitions use the column-reversed matrices of Section 1. The natural numbers in the count theorems are counts of original tapes. For $r$ pairs and two free digits there are $q^{4r-1}$ such tapes. The reduced enumeration in the manuscript uses $q^{3r}$ representatives.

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

## The comparison for all widths

In [JointCriterion.lean](JointCriterion.lean), [`success_cell`](JointCriterion.lean#L17) identifies nonsingularity with one cell of the joint rank distribution. The theorem [`prob_rank_formula`](JointCriterion.lean#L39) divides that exact count by $q^{4r-1}$. Thus [`even_control_iff`](JointCriterion.lean#L45) states the even-width probability estimate as a single integer count compared with a rational threshold.

The files [JointEven.lean](JointEven.lean) and [JointOdd.lean](JointOdd.lean) prove 19 strict comparisons for rational $q\ge3$ by clearing positive denominators and expanding in $q-3$. The file [JointBounds.lean](JointBounds.lean) handles the binary comparisons by rational arithmetic and assembles both ranges in [`evenBound_gt`](JointBounds.lean#L71) and [`oddBound_gt`](JointBounds.lean#L100). The polynomial signs and the two tail comparisons hold for the explicit expressions in these files.

## Remaining work

The theorem [`paired_of_controls`](Verification.lean) proves the full conclusion of Theorem 1 conditional on the following two estimates for the actual probability with $p=n-2$.

| Hypothesis | Width | Required estimate |
| --- | --- | --- |
| [`EvenControl`](JointBounds.lean#L142) | $n=2r$, $r\ge3$ | $Q_{n-2}\ge\mathrm{evenBound}(q,r)$ |
| [`OddControl`](JointBounds.lean#L145) | $n=2u+1$, $u\ge2$ | $Q_{n-2}\ge\mathrm{oddBound}(q,u)$ |

The smaller widths have direct unconditional proofs. For the one-free-digit case [`odd_iff_oneFree`](JointBounds.lean#L157) transports the odd-width comparison to the next even width.

The two estimates still require a formal link from the original tape to the reduced random states, control of the degree tails and the estimates for state transitions. The trace identities use explicit hypotheses about their inputs. The distribution of those inputs is not proved here. Neither probability estimate has been introduced as an axiom.
