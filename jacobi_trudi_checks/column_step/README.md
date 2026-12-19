[← Checks for the paper](../README.md)

# Three and four parts: the check behind Theorems 8 and 9

Programs and logs for Theorems 8 and 9 of the paper *Concatenated Hankel blocks over finite fields and a conjecture of
Blasiak, Dwivedi and Grinberg on Jacobi-Trudi determinants* (Section 5, "Three and four parts"). Added on 19 December 2026.

P(λ) is the probability that the Jacobi-Trudi determinant of λ is 0 when h_1, h_2, … are independent and uniform on F_q, and
u_k = 1 − (1 − 1/q)(1 − 1/q^2)⋯(1 − 1/q^k) is the bound of Conjecture A (Anzis, Chen, Gao, Kim, Li and Patrias) for k parts.

## Statements

- **Theorem 8.** Let λ have three parts with λ_3 ≥ 3, a = λ_1 − λ_2, b = λ_2 − λ_3. For every prime power q: P(λ) = 1/q if
  a = b = 0; P(λ) = u_2 if (a, b) is (0, 1), (1, 0) or (1, 1), or if one of a, b is 0 and the other at least 2;
  P(λ) = u_3 − (q − 1)^2/q^6 if one of a, b is 1 and the other at least 2; P(λ) = u_3 if both are at least 2. With
  Proposition 7 of the paper (Durfee square of side at most 2), Conjecture A holds for every partition with at most three
  parts.
- **Theorem 9.** Let λ have four parts with λ_4 ≥ 4. Then P(λ) ≤ u_4 for every prime power q, with equality exactly when the
  three differences of consecutive parts are at least 3.
- **Not proved.** Four parts with λ_3 ≥ 3 and λ_4 ≤ 3, and five or more parts in general. Conjecture A stays open.

## What the program checks, and what is proved by hand

Let c_i = λ_i − i + 1, E = {c_1, …, c_k}, and A = span{t^c : c in E}. A subspace V of the polynomials of degree less than k
lies in the kernel of the matrix with probability q^(−dim AV), and Möbius inversion over the subspaces gives

    1 − P(λ) = Σ_V (−1)^(dim V) q^(C(dim V, 2)) q^(−dim AV).

For k = 4 the paper derives, for every q:

1. lines and the whole space: dim AV = 4 and σ = 4 + Σ min(gap, 4);
2. hyperplanes, exactly: V is the kernel of a form ℓ, and dim AV = σ − κ(ℓ), where κ(ℓ) is read off the gaps for the points
   of the twisted cubic and for eleven classes of the other points (`HCLASS` in the program);
3. planes: the sum of q^(8 − dim AV) is [4;2] + A1 (q^3 − 1) + A2 (q^2 − 1) + A3 (q − 1), where Aj is the number of planes U of
   A with (largest degree) − (degree of the gcd) = j; A1 and A2 are found exactly, and A3 is bounded below by five explicit
   families of planes.

The planes enter with the sign +, so this gives a Laurent polynomial L(q) ≤ 1 − P(λ) for each of the 64 gap patterns.
`four_parts_all_q.py` builds L(q) from these rules and expands L(q) − (1 − u_4), times a power of q, in y = q − 2. No
coefficient is negative in any of the 64 cases, which proves the bound for every q ≥ 2. The expansion is identically 0 only
when the three gaps are at least 4. This last step is the only part of the proof done by machine, and it uses integers only.
The same file checks L(q) ≥ (1 − 1/q)·(probability that the first three columns are independent).

For k = 3 everything is exact and the six values of Theorem 8 follow by hand; `four_parts_validate.py` recomputes them.

## Files

| File | Purpose |
| --- | --- |
| `four_parts_all_q.py` | The rules of steps 1 to 3 as Laurent polynomials in q, and the expansions in q − 2. `python3 -I four_parts_all_q.py N out.jsonl` also checks the step from three to four columns for every gap pattern with 5 to N rows. |
| `four_parts_all_q.jsonl` | Output of the run with N = 10: one line for each of the 64 patterns (A1, A2, the lower bound for A3, L(q), the probability for three columns, the two expansions), then one summary line for each number of rows from 5 to 10. |
| `four_parts_validate.py` | Exact counts with field arithmetic: every plane and hyperplane V of F_q^3 and F_q^4 is listed and dim AV is found by elimination, for q = 2, 3, 4, 5, 7, 8, 9, 11, 13. Compared with the rules: the hyperplane sum, A1, A2 and the three-column probability must agree, the five families must not exceed A3, L(q) must not exceed the exact value, and the six values of Theorem 8 must be exact. |
| `four_parts_validate_log.txt` | Log of its run of 19 December 2026. |

## Runs of 19 December 2026

Run on the author's computer (four processors, Python 3.10.12). `four_parts_all_q.jsonl` was produced a second time on
another machine with Python 3.13.18; the two files are identical.

| Script | Result | Time |
| --- | --- | --- |
| `four_parts_all_q.py 10` | Four rows: 64 patterns, no negative coefficient in either expansion. Five to ten rows: 349,440 patterns, no negative coefficient | 56 s |
| `four_parts_validate.py 13` | 5,427 comparisons at nine field sizes, none failed | 33 s |

## Three columns, up to ten rows

The rules hold for any number n of rows. For every gap pattern with n ≤ 10 the expansion of
L(q) − (1 − q^(3−n))·Pr[first three columns independent] has no negative coefficient. With the steps for the first three
columns, which are proved for every n (the proof is in the working notes of the paper, not in the repository), this gives for every q and every λ with k ≤ 10 parts and
λ_k ≥ k: the first four columns of the matrix are independent with probability at least
(1 − q^(−k))(1 − q^(1−k))(1 − q^(2−k))(1 − q^(3−k)). For every n it is not proved.

## The dependence on q

Exact counts at q = 2, 3, 4, 5, 7, 8, 9, 11, 13, 17, 19 and 23 give A3 as one polynomial in q for 60 of the 64 patterns.
For the other four they give: gaps 1, 2, 1: q^3 + q^2 + (q − 1)χ(q), with χ(q) = 1, −1, 0 for q ≡ 1, 2, 0 mod 3; gaps 1, 3, 1:
q^2 − q + 1 for odd q and q^2 for even q; gaps 1, 3, 2 in either order: 3q − 2 for odd q and 2q − 1 for even q. So for these
partitions, which have no constant entries, P(λ) is not a rational function of q; for example
P(a + 1, a + 1, a, a) = u_2 − χ(q)(q − 1)^2/q^7 for a ≥ 4 at these twelve field sizes. The formulas are not proved for every
q. The proof of Theorem 9 does not use them: it uses A3 only through the lower bound. The counts at 17, 19 and 23 were made
with a C program that is not in the repository yet.

## Limits

- No mathematician has reviewed the proofs. Claude (Anthropic) wrote the proofs and the programs; the kernel law and the
  question of classifying the planes, from which the theorems start, were proposed by Kareem Ibrahem.
- The last step of the proof of Theorem 9 is a computation: 64 expansions with integer coefficients.
- The other programs of 19 December 2026 (the accounting by stages, the exact method for the joint statement across widths,
  the grouping by product rank) and their logs are on the author's computer. They are added in a later commit.
