[← All findings](../README.md)

# Preservation, loss and recovery under parameterized transformations

This folder holds one mathematical investigation, the checks that were run on it, and the earlier
statements it started from. Those statements are the results of the paper in
[`../orbit-sketches/`](../orbit-sketches/).

**The question.** Can the preservation, loss and recovery of algebraic information under parameterized
transformations be characterized through a common mathematical mechanism?

**The setting.** A linear family of maps over a finite field or over Z/N, with a parameter that is drawn at
random or chosen. The leading example is the Krylov sketch of a matrix Z: its rows are s, sZ, …, sZ^(k−1), and
its parameter is the seed s. A subspace is *preserved* by a parameter when the map is injective on it.

**The answer of the report.** No single mechanism produces all the results. One accounting rule is shared by
every result: preservation says that a relative kernel is zero, loss is the dimension of that kernel, and
recovery is exact when it is zero. Four mechanisms then supply what the others cannot: counting with a uniform
parameter, the algebra of the family, generic position, and symmetry. Unification stops at three boundaries:
parameter sets that are not linear (the windows of one sequence), small fields, and simultaneous events. The
division into mechanisms is a classification made in the report, not a theorem.

The work was produced using Claude to execute and run the generator architecture built by Kareem Ibrahem
(AARD, Arithmetic Abstraction and Relational Discovery).

![Mechanism map](docs/figures/mechanism-map.png)

## What is here

| Path | Contents |
| --- | --- |
| [`docs/report.md`](docs/report.md) | The report: 120 numbered results R1 to R120, each a theorem, a counterexample or a labelled observation, with the tests, the formal verification, the status of every claim, related work, open questions and sources |
| [`docs/proofs.md`](docs/proofs.md) | The written proofs |
| [`docs/theorem-index.md`](docs/theorem-index.md) | The 37 earlier AARD statements one by one: the theorem of the report that contains each, its proof, its Lean reference |
| [`docs/general-theorems.md`](docs/general-theorems.md) | The named general theorems behind the results, with their place in Mathlib |
| [`docs/referee-review.md`](docs/referee-review.md) | A literature review and a referee's reading of the report: sixteen weak points and what was done about each |
| [`docs/recent-work.md`](docs/recent-work.md) | The source of list C and its formal proofs, the publications found around it on 15 December 2026, and nine directions that the report had not investigated, with what was done with eight of them on the same day (R84 to R91); and the literature reviews of 15 and 16 December 2026, the second for the twelve recommended improvements behind R102 to R111; and the papers read in full on 17 December 2026 behind R113 and R114, with the searches for the family of R114 and for its blow-ups, the search behind R117, and the check and the reading behind R118 to R120; and, on 18 and 19 December 2026, the cited works that were then read in full, with what the reading changed |
| [`docs/pdf/`](docs/pdf/) | The same six documents as paginated PDF files. Display formulas appear there as LaTeX source; the markdown files show them rendered on GitHub |
| [`aard/`](aard/) | The earlier AARD findings as statements: results A1 to A37 of version 9 of the paper *Random Krylov matrices of a nonderogatory matrix: independent minors and rank preservation*, the literature it cites, and list C: the hypothesis it uses and the 41 Lean statements of the archive that the hypothesis comes from, with a note that names the source |
| [`lean/`](lean/) | A Lean 4 project: 208 theorems in 20 files, proved from Mathlib |
| `tests/` | 76 Python scripts, E1 to E75, with their helper modules and the log of their runs. **Not in the repository yet**; they are added in a later commit |

## Standing of the results

Read this before relying on a result.

1. **No independent review.** Claude wrote the proofs. No mathematician has reviewed them independently, and
   nothing here has been peer reviewed.
2. **"Derived here" is not a claim of novelty.** The report labels a result "derived here" when it is proved in
   the report and absent from the earlier AARD statements. A literature search of 11 December 2026 found
   published work that contains or anticipates fifteen of the results. The search was not exhaustive. The
   report's Related work section sets each of those results against the work found.
   R55 to R83 were added on 13 December 2026, after that search. The Status paragraphs of the four sets of
   additions say which of them are known or classical in substance and what was searched for them.
   R84 to R91 were added on 15 December 2026, from the directions listed in
   [`docs/recent-work.md`](docs/recent-work.md). Their Status paragraph says which parts are proved there, which
   rest on cited theorems that were not read in full, and which are conditional on list C.
   R92 to R95 were added the same day: three statements proposed by Kareem Ibrahem, checked and sharpened, and
   one found on the way. Their Status paragraph says that they are proved without hypothesis, that one identity
   was verified by computer algebra only, and that no search of the literature was made for them.
   R96 to R101 were added on 15 and 16 December 2026, from the example with pure powers in R89 and from a
   second literature review: the least universal period for every order (R96), the bound k ≥ q + 2 for a
   subspace on which every seed fails when q ≥ 3 (R97), windows with pure powers (R98), a count of failing
   shifts by sign changes (R99), the overlap law over Z/p^k (R100) and a bound for open question 12 over a
   fixed finite field (R101). Their Status paragraph says that R96, R97, R99 and R100 are proved there, that
   R98 quotes published theorems and marks its one use of Beal's conjecture, that R101 rests on two cited
   theorems that were not read in full, and that a search of that size does not show that a result is new.
   R102 to R111 were added on 16 December 2026, for a table of twelve recommended improvements that Kareem
   Ibrahem sent with the statement that theorems of the report, with published findings beside them, suffice
   to carry them out. Two of the improvements were already in the report (R93, R94). The ten results are: the
   cost of the kernel law (R102), what R25 excludes and what it does not: the analytic rank, and the points of
   the asymptotic spectrum other than the cut ranks, with what they give for preservation (R103),
   a condition on the characteristic polynomial under which no subspace fails at every seed (R104), the step
   between the precisions p, p², … (R105), blow-ups, stacks and the noncommutative rank (R106), decision
   diagrams and the least memory of an adaptive process (R107, R108), a bound for open question 12 that does
   not depend on the field (R109), and two refinements for windows (R110, R111). Their Status paragraph says
   which parts are proved there, that R102 and R104 carry out their rows only in part, that R103 and R106
   quote published theorems and preprints that were read in part, with short arguments added, that R109 is
   proved there for every field, for finite fields by the argument of a preprint of 1 December 2026 that the
   proofs write out, and that no Lean theorem was written for the ten. Kareem Ibrahem supplied six of the
   papers used, and the Sources of the report say which parts of each were read.
   R112 and R113 were added on 17 December 2026. R112 records an observation of Kareem Ibrahem, with his
   example: the second term of the failure probability of a subspace that is not invariant is not a constant,
   and it changes with the field. The report adds a product rule over the largest invariant subspace, with
   closed cases. R113 uses a seventh paper that he supplied, on the edge of the asymptotic spectrum, which was
   read in full: the Harder–Narasimhan filtration of a family gives its Hall bound, its bound for stacks and
   the points of the spectrum with weight zero on the parameters; for one copy of a family no point of the
   spectrum says more than the Hall bound and the largest slope, and for Kronecker powers these points give
   the exact rate. Their Status paragraph says which statements are that paper's and which are derived, that
   one statement of R112 rests on a single enumerated instance, that no search of the literature was made for
   R112, and that no Lean theorem was written for the two.
   R114 was added the same day, from a proposal of Kareem Ibrahem: for exterior multiplication from the p-th
   to the (p+1)-th exterior power in dimension 2p + 1, the computable number d_h of R106 is 1 and the least
   number of stacked members is p + 1, about half of log₂ k. So the logarithmic factor in the bound of R106
   is needed. The family and its ranks are published (Derksen and Makam 2018; Kareem Ibrahem supplied the
   arXiv version, which was read in full and has no statement on stacks), and two searches do not show that
   the statement on stacks is new. The least size of an injective blow-up is p + 1 over every field: no
   smaller size is injective, by the stacks, and a blow-up of that size is published (Derksen and Makam 2019,
   read only in an automatic account of the arXiv version). The proofs give a second proof of the published
   statement. For the other sizes the report records what the two papers and a preprint of 2026 state and
   what a test finds for p ≤ 7; the general case is not derived.
   R115 and R116 were added the same day, after Kareem Ibrahem supplied a preprint of 10 December 2026 that
   states a proof of the abelian quotients conjecture of Kovács and Praeger (Lee and six co-authors,
   arXiv:2612.17646; read in full, not reviewed). R115 rests on its Theorem B: the orders of the roots of
   unity in the splitting field of a rational polynomial of degree n are the r for which the prime powers of
   the cyclic factors of (Z/r)* sum to at most n. R96 had left this as a case of that conjecture; for n ≤ 17
   results published before the preprint already decide it (Kovács and Praeger 1989, read in full, with R96). R116 does not rest on the preprint: it gives the least number of
   roots of a rational polynomial two of whose roots have a quotient of order r, for every r up to 45 and
   for 60, by a count over the subgroups of affine groups, and the complete list of orders for at most
   seven roots. No Lean theorem was written for the two.
   R117 was added the same day, after Kareem Ibrahem asked whether R116 can be generalized to every order.
   It gives that number for every r by a formula, with a proof that uses no enumeration. For r = 2^k·m with
   m odd, it is the least of φ(r), of φ(a) + φ(b) over the coprime a and b with product r, and, when 8
   divides r, of 2^(k−2)·(φ(a) + φ(b)) over the coprime a and b with product m. A product of two cyclotomic
   polynomials is best whenever 8 does not divide r. Otherwise it can fail to be best, first at r = 280,
   where (1 + i)·ζ₅ and √2·ζ₇ have 20 conjugates together, against 22. The bound for conjugate roots inside
   the proof is published (Drungilas and Dubickas 2004, not read in full). A search of 17 December 2026
   found no statement of the least number for roots that are not conjugate; the search was not exhaustive.
   No Lean theorem was written for R117.
   R118 to R120 were added the same day, from two statements that Kareem Ibrahem proposed. R118: if a
   variable t occurs in one entry of a square matrix, the determinant is t·C + D, and at a point where the
   cofactor C is not zero exactly one value of t gives a singular matrix, so t = 0 or t = 1 does not, over
   every field. Finding such a point is the same question for a matrix one size smaller. R119: along a
   staircase of p such entries exactly (q − 1)^p values make every nested minor nonsingular, and p
   determinants find a nonsingular point with values 0 and 1. R120: in a Jacobi–Trudi matrix the step
   repeats D times, where D is the side of the Durfee square, once the zero parts of the smaller partition
   are removed, so the probability of a zero determinant is at most 1 − (1 − 1/q)^D. This bound is exact
   for hooks. It is weaker than the upper bound that Anzis and five co-authors conjecture whenever D ≥ 2,
   and it does not prove that conjecture. The first step for Jacobi–Trudi matrices is published in their
   paper (2018, read only in an automatic account of the arXiv version). R118 is elementary, and the
   problem behind it, maximum rank matrix completion, is a published one (Ivanyos, Karpinski and Saxena
   2010, read in its abstract only). No search was made for earlier statements of R119, and none beyond
   that paper for R120. No Lean theorem was written for the three.
3. **The formal verification is partial.** The Lean project states six results in full (the kill law R1, the
   kernel law R2, uniform loss R17, the counterexample R25, the equivalence in R21 and the main statement of
   R92) and checks proof steps of fifty-five more. Fifty-nine results have no Lean theorem, among them the
   nineteen of 16 and 17 December 2026, R102 to R120. The theorem for R84
   is conditional: it takes three parts of one statement of list C as its hypothesis. Seventy-six of the 208
   theorems were added on 16 December 2026. Those about windows are statements about a function u·A·v: the
   step from a sketch and a subspace to that function is in the written proofs only. The report's Formal
   verification section lists the coverage result by result.
4. **A test is not a proof.** The scripts enumerate every parameter value over the small sizes named in the
   report's Tests section and compare exact fractions; some tests sample, and the report says which.
5. **One result rests on formal proofs made elsewhere.** A32(a) and (b), derived in R35, use Hypothesis S,
   an effective solution of the Skolem problem. When the report was written the hypothesis had no proof. It
   is part of a Lean statement published by Levent Alpöge on 7 December 2026, and Lean proofs of his 41
   statements were posted and independently checked from 12 to 14 December 2026. The proofs were not checked
   here, their identifiers are machine-made strings, and no written account of them was found on 15 December
   2026. The results
   stay marked conditional on the hypothesis. The report's addition of 15 December 2026 gives the record.
6. **Not every earlier statement is recovered.** 35 of the 37 AARD statements follow from the theorems of the
   report as special cases, at least in part. A28 is not derived. For A37 two variants are proved, and the
   lemma itself awaits a comparison with the paper.
7. **The referee review leaves work open.** Of its sixteen weak points, four are closed and twelve leave
   something that an edit cannot supply. Its last section says which.

## Which list each part uses

The earlier statements come as three lists that do not have the same standing ([`aard/`](aard/)). The rule set
with them is that anything derived from them says which list it used, and that a result that uses anything from
list C is conditional and is marked so.

- **List A**, the statements proved in the paper. The report assumes none of them. It proves its results from
  two classical principles, written P1 and P2, and from named general theorems, and then reads the statements
  of list A as special cases. AARD numbers in the report are cross-references.
- **List B**, the literature cited by the paper. The report has its own Sources section, which says for each
  source how it was read.
- **List C**, Hypothesis S and the 41 Lean statements of the archive it comes from, published by Levent
  Alpöge on 7 December 2026. Only item C0, Hypothesis S, is used, in R35, and the results that depend on it
  are marked conditional. On 8 December these statements had no proofs. Lean proofs were posted and independently checked
  from 12 to 14 December, and they were not checked here; the note at the end of
  [`aard/known-values.md`](aard/known-values.md) gives the record.

## Checking the work

**Lean.** With [elan](https://github.com/leanprover/elan) installed:

```
cd lean
lake exe cache get
lake build
lake env lean Aard/Axioms.lean
```

The first command fetches Mathlib's prebuilt files, the second builds the 20 files, and the third prints the
axioms that 167 of the theorems depend on: none beyond `propext`, `Classical.choice` and `Quot.sound`.
[`lean/README.md`](lean/README.md) says what was run to check this copy, and
[`lean/THEOREMS.md`](lean/THEOREMS.md) lists every theorem with the result it supports.

**Tests.** The scripts and the command that runs them all arrive with the `tests/` folder. The report's Tests
section describes each test and its result.

## Not in this folder

- The paper itself, version 9 of *Random Krylov matrices of a nonderogatory matrix: independent minors and
  rank preservation*, with its tests and its own Lean files. They are in
  [`../orbit-sketches/`](../orbit-sketches/); `aard/` here holds its statements only.
- The Lean files of list C and their proofs. [`aard/known-values.md`](aard/known-values.md) lists the 41
  statements by file name and says where the archive and the posted proofs are.
- The works cited. The Sources section of the report gives a reference for each.
