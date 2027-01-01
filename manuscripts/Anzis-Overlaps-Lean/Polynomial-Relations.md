# Polynomial relations and independent groups

All Lean declarations listed here are in the namespace `Anzis.Relations`.
Import `RelationsGain` to obtain all thirteen modules. The modules compile
with Lean and Mathlib 4.19.0 and warnings treated as errors.

## A proved family of full matrix comparisons

**Theorem 4 with groups of size at most two, including the equality criterion.** The theorem [`independent_groups_two`](RelationsMatrix.lean#L146) compares the exact finite probability of row independence of the square window matrix to

$$B_n=\prod_{j=1}^{n}(1-q^{-j}).$$

A group $(a,0)$ gives a single row starting at $a$. A group $(a,d)$ with $0<d<n$ gives rows at $a$ and $a+d$. The next group starts at least $n$ positions after the last start. The hypotheses require an initial start of zero, exactly $n$ rows, an adequate tape length, and $0\le p<n$. There is no numerical lower threshold on $n$. The proof is uniform over finite fields, arbitrary gaps between groups, and arbitrary numbers of groups.

The probability [`matrixQ`](RelationsMatrix.lean#L29) uses the row vectors from one finite tape, with the first $p$ digits overwritten by zeros followed by one for positive $p$. The overwritten coordinates have constant multiplicity. The formal event is `LinearIndependent` over the field. The theorem [`matrix_eq`](RelationsMatrix.lean#L124) identifies that event's probability with the final-span model. The lemmas [`free_reduction`](RelationsTape.lean#L111) and [`prescribed_reduction`](RelationsTape.lean#L135) justify sampling the groups independently by translating the original tape.

* Equality holds exactly at $p=0$ when all the groups are singletons.
* At $p>0$, [`independent_groups_two_prescribed`](RelationsMatrix.lean#L158) proves the stronger lower bound $B_{n-1}$.
* At $p=0$, [`matrix_gain`](RelationsGain.lean#L82) certifies a margin of $B_{n-2}q(q^{-(n+d)}-q^{-2n})$ for any chosen overlapping pair at distance $d$. This margin is positive by [`bonus_pos`](RelationsGain.lean#L36) and [`bench_pos`](RelationsGroups.lean#L36).

The proof uses the exact contribution of the simultaneous zero of two projected vectors. There are $q+1$ projective relation tests and a simultaneous zero is counted in all of them. Removing the $q$ extra copies in [`line_balance`](RelationsPair.lean#L35) yields [`pair_gain`](RelationsPair.lean#L115). Homogeneity bounds this correction on every quotient. The first overlapping pair gives a strict gain. The group permutation lemma [`attain_perm`](RelationsSpan.lean#L124) allows any pair to be sampled first. The pivot calculation [`pivot_success`](RelationsPivot.lean#L92) treats prescribed tapes separately.

## General polynomial calculations

| Result | Lean theorem |
| --- | --- |
| Polynomial pairing on arbitrary overlapping windows | [`pairing`](RelationsModel.lean#L79) |
| Character sum for prescribed row combinations, cleared of denominators | [`prescribed_count`](RelationsCharacters.lean#L65) |
| Free count by multiplication kernel or by image dimension | [`free_count`](RelationsRank.lean#L60), [`free_by_rank`](RelationsRank.lean#L77) |
| Feasibility by vanishing of the impulse on the projected kernel | [`count_pos_iff`](RelationsRank.lean#L135) |
| Probability by projected image dimension on the feasible branch | [`prescribed_by_rank`](RelationsRank.lean#L103) |
| Exclusion of admissible rank-one tensors | [`rank_one_excluded`](RelationsLines.lean#L25) |
| Exact single-relation probability and low-start impossibility | [`line_count`](RelationsLines.lean#L67), [`low_line_impossible`](RelationsLines.lean#L85) |

## Scope

This formalization does not prove Theorems 1 through 3 in their full ranges, the larger group case of Theorem 4, its quantitative estimate involving all multiplicities at once, or the unrestricted Anzis inequality. The single-pair margin is a different estimate. The family proved here intersects multiple theorems when their hypotheses overlap.

## Source order

`RelationsModel`, `RelationsCharacters`, `RelationsRank`, `RelationsLines`, `RelationsPair`, `RelationsWindows`, `RelationsGroups`, `RelationsPivot`, `RelationsSpan`, `RelationsTape`, `RelationsComparison`, `RelationsMatrix`, `RelationsGain`.
