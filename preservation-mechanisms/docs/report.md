# Preservation, loss and recovery under parameterized transformations

11 December 2026 · Kareem Ibrahem

> **Repository copy.** This is the *Report* tab of the project's working document, revision 697, exported on 16 December 2026. In the text a "tab" is one of the six files of this folder: [Report](report.md), [Proofs](proofs.md), [Theorem index](theorem-index.md), [General theorems](general-theorems.md), [Referee review](referee-review.md), [Recent work and avenues](recent-work.md). The Lean project that the text calls `aard_lean_project.zip` is the folder [`lean/`](../lean/); the test scripts E1 to E65 and their log belong to the folder `tests/`, and the top-level [README](../README.md) says what is in the repository. Display formulas are LaTeX; [pdf/report.pdf](pdf/report.pdf) is a typeset copy.

## Abstract

**Question.** Is the preservation, loss and recovery of algebraic information under a parameterized transformation governed by one mechanism? The report studies linear families of maps over a finite field or over Z/N, with the Krylov sketches of a matrix as the main case, and the windows of one sequence over the integers or an ordered field.

**Answer.** No single mechanism produces all the results. One accounting rule is common to them: a subspace is preserved when a relative kernel is zero, loss is the dimension of that kernel, and rank additivity measures what a recovery still lacks. Four mechanisms follow: counting with a uniform parameter, which gives every exact law, the algebra of the family, generic position, and symmetry. Counting and generic position do not imply one another over a fixed field, and the three cut ranks of a family cannot be merged into one invariant of their kind (R25). The division is a classification made here, not a theorem. Unification stops at three boundaries: parameter sets that are not linear, small fields, and simultaneous events.

**Results.** There are 101 numbered results: theorems, counterexamples and labelled observations. The law of the kernel is exact for every linear family with a uniform parameter over a finite field (R1, R2) and for Krylov sketches over Z/N (R5, R55), and 35 of the 37 statements of list A are special cases of the theorems, at least in part. For a Krylov sketch and a subspace that is not invariant, the failure probability is (1 + e)/q up to an error of at most k⁴/q², where e counts the eigenvectors in the subspace whose eigenvalues lie in the field (R40, R93). Further laws cover dependence, prediction and inverse problems, recovery by stacked seeds and its cost, and the repeated use of one parameter. For the windows of one integer sequence the failing shifts are whole classes modulo a computable period and a finite set, without hypothesis (R48), and the period is bounded by the size of the matrix (R85), with its least universal value known for every order (R96). Locating the finite set is the Skolem problem for the window sequence: certificates settle single instances (R50, R88), and the general statement is conditional on list C (R35, R84).

**Standing.** Kareem Ibrahem proposed many of the statements, and the sections say which. Claude wrote the proofs, and no mathematician has reviewed them independently. Lean 4 states six results in full and checks proof steps of fifty-five more; forty have no Lean theorem. Sixty-six test scripts check the statements by computation, over every stated parameter value unless they say that they sample. "Derived here" is not a claim of novelty: a literature search of 11 December 2026 found published work that contains or anticipates fifteen of the results R1 to R54, and R55 to R101 were added after it. No statement of list A is assumed. List B and the cited papers supply classical theorems. The results that use list C are marked conditional, and no proof of list C was built or checked. Seventeen questions are open.

## Summary of results

The 101 results fall into eleven groups, and each result is named once. The sections give the statements, and their Status paragraphs give the standing of each.

| Group | What is established | Results |
| --- | --- | --- |
| Accounting | Every preservation statement says that a relative kernel K\_θ(W, N) is zero. Loss is the dimension of that kernel. Recovery is exact when it is zero, and rank additivity measures what is missing otherwise | R21 |
| Counting | For a linear family with a uniform parameter, the evaluation rank ρ and Möbius inversion give the full law of the kernel, unchanged outside the Krylov family. The law extends to Krylov sketches over Z/N and to two independent seeds, and ρ is a q-polymatroid | R1 to R6, R23, R55, R56, R58, R65, R66, R70 |
| Algebra of the family | Module structure and duality add no probability. They describe how ρ varies: a Krylov sketch is a multiplication in F\[t\]/(χ) followed by a truncation, and its duality is the adjointness of a Frobenius form | R7 to R10, R64 |
| Generic position | Polynomial identities decide whether a good seed exists over an extension field. Over a fixed small field this is independent of counting in both directions. Every seed can fail on a subspace only when k ≥ q + 1 and χ has factors of multiplicity at least q, and for q ≥ 3 only when k ≥ q + 2 | R11 to R14, R40, R41, R51, R93, R97 |
| Symmetry | Conservation laws give lower bounds for every distribution of sketches and identify the optimal families, which counting cannot | R15 to R17, R27 |
| The family as a tensor | A family has three cut ranks, ρ, ι and σ. They cannot be merged into one invariant of their kind, and they do not decide whether an injective member exists. Slicings, blow-ups and compositions are read on the same tensor | R24, R25, R71 to R75 |
| Dependence, prediction and inverse problems | Kill events correlate positively, and injectivity has no fixed sign. A failure spreads to every larger subspace, and a preserved part of dimension j leaves only the risk of the other k − j dimensions. The preservation probabilities of all k-subspaces determine the law of the kernel. The law of the transformation needs the shifted probabilities | R18 to R20, R22, R29 to R34, R37 to R39, R43, R45, R57, R59, R60, R63, R69 |
| Recovery | Stacked seeds repair small-field failure, as blocking does in the block Wiedemann method. The cheapest repair is a minimum-cost cover of a polymatroid: greedy choice is exact for members of rank one, and the problem is hard from rank three on. A stack of Krylov sketches with k rows recovers the whole space with max(t, ⌈n/k⌉) seeds, where Z has t invariant factors | R26, R36, R42, R53, R61, R67 |
| Windows of one sequence | For integer data the failing shifts are whole classes modulo a computable period, found by identity tests, and a finite set. The period is bounded by the size of the matrix. Ranks, simultaneous failure and signs follow the same pattern. Locating the finite set is the Skolem problem for the window sequence: certificates settle single instances, and the general statement is conditional on list C | R28, R35, R44, R46 to R50, R52, R84 to R91, R94 to R96, R98, R99 |
| Repeated use of one parameter | Each new evaluation is governed by its overlap with what was already evaluated. The weight q^Ω compares one shared parameter with fresh ones. The interface of past and future is the least memory of the process, also over a finite abelian parameter group | R62, R68, R76 to R83, R92, R100, R101 |
| Reach into the literature | The rank condenser of Forbes and Shpilka is the window family of a Krylov sketch whose eigenvalues are the powers of one element. The expansion by weights of bases gives its bound with the count k(n − k) and a strong form | R54 |

## Outcome against the nine requirements

The request that started this report set nine requirements. The table says what was reached for each.

| Requirement | Outcome | Where |
| --- | --- | --- |
| 1. Derive existing results from stated principles | 35 of the 37 AARD statements are special cases of theorems proved here from P1, P2 and named general theorems. A28 is not derived, for A37 two variants are proved, and A32(a) and (b) are conditional on Hypothesis S | [Theorem index tab](theorem-index.md), [Proofs tab](proofs.md) |
| 2. Dependence and independence | Positive correlation of kill events, no fixed sign for injectivity, independence across invariant summands and across the two seeds, an exact law for pairs by distance, with proved signs for two and three rows, and conditional odds for every distribution; the marginals determine the joint law, and with all dimensions the kernel law of every rank; relative kernels do not determine the law of T, shifted injectivity does | R18–R21, R27, R29, R31, R32, R34, R37, R38 |
| 3. Conditions for simultaneous preservation | Rank profile fails with probability at most r/q one-sided and 1/(q − 1) + r/q two-sided, against 2r/(q − 1) in A8(ii); exact law for several minimal polynomials; a stack of seeds is injective for some size exactly when there is no common kernel; no sketch with k rows preserves a whole pencil; an exact criterion for realizable preservation maps; a finite certificate for every window of one integer sequence; the row counts for which stacked Krylov sketches are invertible; whether some window preserves several subspaces at once, decided by finitely many windows; a common good seed for any q − 1 subspaces when χ is squarefree; the classes of shifts on which several subspaces fail together | R22, R23, R26, R30, R34, R35, R42, R46, R51, R86 |
| 4. Obstructions and counterexamples | Twenty-one explicit instances, including total failure over F₂ | Obstructions |
| 5. Exact predictions | Kernel law, biased seeds, modulus N, all planes, probe, first minor, joint readout, stacked seeds, pairs by distance, covariances for any number of rows, conditional odds, the kernel law recovered from the preservation probabilities, the cost of recovery for stacks priced by class, the kernel law of every rank, the rank law from level sums, the law of T from shifted injectivity, the spectrum of the orbit system for Krylov kernels, the failure probability of every subspace to first order, the threshold for total failure, the least number of stacked seeds, the order of products of window sequences, the period of the failing shifts, the polynomials whose minors can be dependent as functions, the failing cosets of a window sequence, the least universal period up to order 6, the number of dominant products | R2, R4, R5, R14, R21–R23, R26, R27, R29, R31, R32, R34, R36, R37, R38, R39, R40–R54, R85, R90 |
| 6. New constructions | Twenty-one, among them semifield multipliers, sketches of strength ℓ and stacked seeds | New constructions |
| 7. Validity outside the Krylov family | Held in every test where the hypothesis held; failed in every control. R54 contains a published theorem about a family outside the Krylov family | Tests |
| 8. Classification of claims | Every claim labelled | Status of every claim |
| 9. Formal verification | 208 Lean theorems, no sorry: six results stated in full, proof steps of fifty-five more, none for forty; the theorem for R84 is conditional on list C; the unformalized statements are listed | Formal verification |

## Theorems, proofs and formal references

Every numbered result R1 to R95 is a theorem, a counterexample or a labelled observation, and the Status section says which; for R55 to R95 it is the Status paragraph of the section that adds them. A theorem is referenced in three ways, and none of them goes through the AARD archive.

- **Proof.** The [Proofs tab](proofs.md) has a section for each theorem; a few short arguments stand where the result is stated.
- **Lean.** The project aard\_lean\_project.zip holds 208 theorems in 20 files, proved from Mathlib v4.36.0 alone. It states six results in full (R1, R2, R17, R25, the equivalence in R21 and the main statement of R92) and checks proof steps of fifty-five more; forty results have no Lean theorem. Seventy-six of the theorems were added on 16 December 2026, and the Formal verification section lists them. The theorem for R84 is conditional: three parts of item C32 of list C enter as its hypothesis. Its file THEOREMS.md lists for every theorem the result it supports and the Mathlib theorems that its compiled proof calls.
- **General theorem.** Where a result rests on a named theorem, or contains one, the [General theorems tab](general-theorems.md) gives the Mathlib declaration, or says that none was found, and gives two counts of its appearance in the literature.

AARD numbers appear in this report as cross-references to the statements that a theorem contains. The table groups the theorems; the [Theorem index tab](theorem-index.md) goes through the 37 AARD statements one by one.

| Theorems | General theorems they rest on | Lean file and core theorems | Statements they contain |
| --- | --- | --- | --- |
| Accounting: the relative kernel and rank additivity (R21) | Rank–nullity; the Schur complement | Linear: two\_sided\_rank, two\_sided\_matrix\_rank | A15, with the exact probe law in place of A15(vi) |
| Counting with a uniform parameter: kill law, kernel law, first moment, biased seeds, modulus N, strength (R1 to R6), readout (R23) | Fibres of a homomorphism; Möbius inversion on subspaces; inclusion–exclusion; the MacWilliams identity; Smith normal form | Counting: fiber\_card\_eq\_ker\_card, card\_eq\_ker\_mul\_image, first\_moment\_exchange, union\_bound, q\_bonferroni | A1, A3, A7, A8, A10, A11, A12(1), A13(1)–(2), A18, A33, A36 and parts of A2, A9 and A26. The critical theorem of Crapo and Rota (B5) and the lemma of Eberly (B26) |
| Algebra of the family: factorization, pair count, duality, bijective evaluation (R7 to R10) | The Chinese remainder theorem; nondegenerate associative forms | Linear: duality\_index, duality\_fail\_iff. Counting: regular\_family\_identity, failing\_multipliers\_bound | A2, A19, A20, A22, A23, A24, A27, A34(i); A35 marks where R10 stops. The Wozencraft count (B29), for semifields too |
| Generic position: independent minors, capacity, point counts, components, total failure, reduced forms (R11 to R14, R40, R41, R51) | Cauchy–Binet; Jacobi–Trudi; Schwartz–Zippel; Lang–Weil; Serre's bound; the Combinatorial Nullstellensatz | Generic: generic\_fail\_count, curve\_fail\_count. Combine: homogeneous\_eval\_ne\_zero. Reduced: reduced\_eval\_ne\_zero, carry\_free\_eval\_ne\_zero | A4, A5, A6, A12(2), A13(3), A14, A16, A17, A21(1)–(2). The theorems of Kaltofen and Saunders (B6) and of Pan and Zhao (B8) |
| Symmetry: conservation for subspaces, flags and pairs, uniform loss (R15 to R17, R27) | Double counting over an orbit | Generic: conservation\_floor | A9 as a floor, A25, A26(b), A34(iii)–(iv) |
| Windows of one sequence: recurrence and sign rule, failing shifts, identity tests, class sums, weights of bases (R28, R35, R44, R46 to R50, R52, R54) | Cayley–Hamilton; the Kronecker product; Vandermonde; Descartes' rule of signs; Skolem–Mahler–Lech; Gale's greedy bases; the hook-content formula | Windows: bilinSeq\_recurrence, simultaneous\_identity\_test, family\_identity\_test, class\_identity\_test. Reduced: class\_sums\_vanish. Generic: nonzero\_roots\_le\_width | A29, A30, A31(iii), A32 conditionally on Hypothesis S, two variants of A37. The rank condenser of Forbes and Shpilka (B24) and its weighted form |
| Dependence, inheritance and inverse problems (R18 to R20, R22, R29 to R34, R37 to R39, R43, R45) | The q-binomial theorem; determinants of meet matrices; the scheme of bilinear forms; Gauss sums | Counting: kill\_events\_correlate, flag\_union\_bound. Files Pairs, Inheritance, Inversion, Shift and Orbit | A8(ii) sharpened. As classical cases: the theorem of Lindström and Wilf for k = n, and the eigenvalues of Delsarte's scheme |
| Stacks and cost: three cuts, stacked seeds, cost of recovery, chain bases, stacks as one sketch (R24 to R26, R36, R42, R53) | Hall's theorem; matroid intersection; the greedy bound for covers; Rosenbrock's theorem | Spectrum: rank\_le\_hall, stack\_ker, recover\_by\_stacking, no\_merged\_invariant. Cost: stack\_gain\_antitone, price\_bound. Combine: transfer\_choice | No AARD statement. Rosenbrock's theorem in module form, over every field |

This analysis was produced using Claude to execute and run the generator architecture built by Kareem Ibrahem.

## At a glance

![Mechanism map. One accounting rule is shared by every result; four mechanisms follow (counting, family algebra, generic position, symmetry); a last box names the three places where unification stops.](figures/mechanism-map.png)

Mechanisms 1 and 3 do not imply one another over a fixed field, and mechanism 4 gives lower bounds that mechanism 1 cannot; the next section says what is proved. Mechanism 2 only describes how the invariant of mechanism 1 depends on the subspace. The grey line under each box names typical AARD results; the [Theorem index tab](theorem-index.md) lists all 37.

## Mechanisms and independence

The four mechanisms are a classification of the results, not a theorem. A mechanism is a set of results proved from the same general theorems: counting from the fibres of a homomorphism and Möbius inversion, the algebra of the family from the Chinese remainder theorem and nondegenerate forms, generic position from polynomial identities, symmetry from double counting over an orbit. Nothing proves that the list is complete.

Two mechanisms are called independent when, for a family over a fixed field, a statement of one kind does not imply the statement of the other kind. Three facts are proved.

- Generic position does not imply counting. Over F₂, for χ = t²(t + 1)² and k = 3, the form f\_W is not zero and all 16 seeds fail on a subspace W (first row of the obstruction table; R41).
- Counting does not imply generic position. For Z = C\_p ⊕ C\_p with p irreducible of degree 2, every plane is preserved with positive probability and no seed is injective in dimension 3 (third row of the table; R13).
- The cut ranks cannot be merged into one invariant of their kind (R25), and they do not decide whether an injective member exists: the diagonal and the alternating 3 × 3 matrices both have the cut ranks (3, 3, 3), and only the first family has an injective member.

The third fact agrees with what complexity theory predicts. Whether a matrix with constant and variable entries has a nonsingular specialization is NP-complete over every finite field ([Buss, Frandsen and Shallit 1999](https://doi.org/10.1006/jcss.1998.1608), Corollary 10), so no invariant that is easy to compute decides existence in general. Symmetry gives lower bounds that hold for every distribution of sketches (R15), where counting gives upper bounds for one family. This is a difference of direction, and no separating example is claimed.

## Setting

Every result here, and every AARD statement, asks whether a random member of a family of linear maps keeps a subspace intact. Three pieces of notation cover all of them.

**Family.** A *linear family* is a bilinear map T : Θ × X → Y of finite-dimensional spaces over a field F. Write T\_θ for the map x ↦ T(θ, x) and ev\_x for the map θ ↦ T(θ, x). The same definition is used over a finite ring such as Z/N.

| Family | Parameter θ | T\_θ x | ev\_x |
| --- | --- | --- | --- |
| Krylov sketch (A1–A22) | seed s in F^n | O\_m(Z, s) x | s ↦ s·\[x, Zx, …, Z^(m−1) x\] |
| Field multiplier (A23–A26, A33–A36) | h in K = F\_q\[t\]/(g) | h·x | h ↦ h·x, a bijection when x ≠ 0 |
| Two-sided (A6, A8, A15, A20) | pair (s, s′) | O(Z, s) A O(Z′, s′)^T | linear in each seed separately |

**Event.** For subspaces W of X and N of Y the *relative kernel* is

```math
K_\theta(W,N)=\{\,w\in W:\ T_\theta w\in N\,\}.
```

Preservation means K\_θ(W, N) = 0. With N = 0 this is injectivity on W. With W the column space and N the null space of A it is the condition rank((AP)²) = rank A of A24.

**Rank functions.** Three functions of a subspace U of X measure a family.

```math
\rho_N(U)=\operatorname{codim}_\Theta\{\theta:\ T_\theta U\subseteq N\},\qquad
\sigma(U)=\dim\sum_{\theta}T_\theta U,\qquad
g(U)=\max_\theta\operatorname{rank}\bigl(T_\theta|_U\bigr).
```

ρ is the rank of the evaluation map on U; it fixes every exact probability. σ and g decide whether any good parameter exists at all, and g(U) ≤ min(dim U, σ(U)) always. For the Krylov family ρ\_0(U) = dim Σ\_{j\<m} Z^j U, the quantity D\_m(U) of A10.

Names. Several notions carry names of this report. The table gives the standard notion behind each.

| Name here | Standard notion |
| --- | --- |
| Kill law (R1) | The image of a uniform element under a homomorphism is uniform on the image |
| Kernel law (R2) | Möbius inversion on the lattice of subspaces; the critical theorem of Crapo and Rota |
| Evaluation rank ρ and the cut ranks ρ, ι, σ (R24) | Flattening ranks of the tensor of the family |
| Hall bound h (R24) | Noncommutative rank of a space of matrices |
| Star law (R30) | The count of the complements through a subspace |
| Lift law and level law (R31, R32) | Decomposition by the eigenspaces of the Grassmann scheme |
| Risk map (R33) | The failure probability as a function on the Grassmannian |
| Strength ℓ (R6) | A design in the scheme of bilinear forms; the rank-metric codes of Delsarte and Gabidulin |
| Stack of seeds (R26) | Blocking, as in the block Wiedemann method |
| Windows with weights (R54) | A lossless rank condenser |

## Mechanism 1: counting with a uniform parameter

For a linear family with a uniform parameter over a finite field, one invariant, the evaluation rank ρ, fixes every exact probability. Two classical principles do all the work.

- **P1, Haar disintegration.** A homomorphism of finite groups sends the uniform measure to the uniform measure on its image, and every fibre is a coset of the kernel.
- **P2, Möbius inversion** on the lattice of subspaces, where μ(0, U) = (−1)^d q^(d(d−1)/2) for dim U = d.

**R1, kill law.** Pr\[T\_θ U ⊆ N\] = q^(−ρ\_N(U)). This is P1 applied to θ ↦ T\_θ|U mod N.

**R2, exact kernel law.** With S\_d the expected number of d-dimensional subspaces of the relative kernel,

```math
\Pr\bigl[\dim K_\theta(W,N)=j\bigr]=\sum_{d\ge j}(-1)^{d-j}\,q^{\binom{d-j}{2}}\binom{d}{j}_{\!q}\,S_d,
\qquad S_d=\sum_{U\le W,\ \dim U=d}q^{-\rho_N(U)} .
```

A10 is the case j = 0, N = 0 of the Krylov family. The law holds for every linear family, Krylov or not.

Cost. The sum has one term for each subspace of W, of the order of q^(k²/4) terms for dim W = k. It is a formula for small k and a tool for proofs, not an algorithm for large k. For a Krylov family on the whole space the terms depend on U only through its profile, the increments of dim(U + ZU + … + Z^(i−1)U), and the sum then runs over partitions. The numbers of subspaces with a given profile are published for an irreducible χ and for the shift ([Bender and others 1992](https://doi.org/10.1016/0097-3165%2892%2990093-A) (not read in full)) and for every operator ([Ram 2026](https://doi.org/10.1017/fms.2026.10193)). Test E46 checks the two formulas by enumeration, compares the regrouped sum with enumeration and with published counts in 464 cases, and evaluates it for n up to 24.

**R3, first moment and sandwich.** S\_1 equals the mean of (q^δ − 1)/(q − 1), where δ = dim K\_θ, and

```math
S_1-q\,S_2\ \le\ \Pr[K_\theta\neq 0]\ \le\ S_1 .
```

The right-hand bound is an equality exactly when δ ≤ 1 for every θ. The counting bounds β of A7, A8, A18, A19 and A20 are bounds on S\_1 for their family, and the Durfee mean of A27 is S\_1 exactly. The gap between S\_1 and the failure probability is the mass on corank 2 and above.

**R4, non-uniform seeds.** Let the seed entries be independent, zero with probability π₀ and otherwise uniform on the nonzero values, and put λ = (qπ₀ − 1)/(q − 1). Then

```math
\Pr\bigl[O_m(Z,s)\,U=0\bigr]=\frac{1}{|C_U|}\sum_{c\in C_U}\lambda^{\operatorname{wt}(c)},\qquad C_U=\sum_{i<m}Z^iU ,
```

and the injectivity law is R2 with q^(−ρ(U)) replaced by this weight-enumerator ratio. For an arbitrary seed distribution of bias ε every kill probability moves by at most ε. Uniform seeds are the case λ = 0. The law depends on the Hamming weights in the Krylov code C\_U, so it is no longer basis-free.

**R5, modulus N.** For the Krylov sketch over Z/N and a submodule W,

```math
\Pr\bigl[O_m(Z,s)\ \text{injective on}\ W\bigr]=\sum_{U\le \operatorname{soc}(W)}\frac{\mu(0,U)}{\bigl|\sum_{i<m}Z^iU\bigr|},\qquad
\mu(0,U)=\prod_{p}(-1)^{r_p}\,p^{\binom{r_p}{2}} .
```

U runs over the subgroups of the socle of W and r\_p is the rank of the p-part of U. A11 is the case of a cyclic W, A10 the case of a prime N.

**R6, strength.** A family has *strength* ℓ if ρ\_0(U) = m·dim U whenever dim U ≤ ℓ. Then it is injective on every W of dimension k ≤ ℓ with probability ∏\_{i\<k}(1 − q^(i−m)), the value for a uniform m × n matrix. Field-multiplier families, and Krylov families with m ≥ 2 rows in which every nonzero x has d\_x ≥ m, have strength exactly 1. The deficiency m·dim U − ρ(U) counts the dual codewords with image in U; for the Krylov family these are the relations Σ Z^i c\_i = 0 with every c\_i in U.

Orbit counting, evaluation-map ranks, incidence counts and invariant factors are four readings of this one mechanism. Orbit–stabilizer gives the image size in R1, invariant factors give it over Z/N, and incidence geometry is the dependence of ρ on subspaces of dimension 2 and more.

## Mechanism 2: the algebra of the family

A Krylov sketch with nonderogatory Z is multiplication in the algebra R = F\[t\]/(χ) followed by a fixed truncation. Its duality is the adjointness of a Frobenius form. Neither fact is a new source of probability; both describe how ρ depends on the subspace.

**R7, factorization.** Choose a cyclic row vector and a cyclic column vector for Z. They identify a seed s with an element h of R and an input x with an element c of R, and define a functional λ on R whose form λ(xy) is nondegenerate. For Z = C\_χ^T, λ is the coefficient of t^(n−1). Then

```math
O_m(Z,s)\,x=\bigl(\lambda(t^{i}\,h\,c)\bigr)_{0\le i<m}.
```

So the sketch kills x exactly when h·c has degree below n − m. O\_k(Z, s) is injective on W exactly when hC has no nonzero element of degree below n − k, where C is the image of W in R. A1 follows at once, and A2(1) is the same identity written as a generating function.

**R8, pair count.** Let C have dimension k, let V be the polynomials of degree below n − k, and let g(c) = deg gcd(c, χ). Then

```math
\#\{(h,c):\ c\in C\setminus 0,\ hc\in V\setminus 0\}=\sum_{c\in C\setminus 0}q^{\,g(c)}\bigl(q^{\max(0,\,n-k-g(c))}-1\bigr).
```

Each term is at most q^(n−k) − 1 and each failing unit accounts for at least q − 1 pairs, which is A19(i). For χ = t^n the count per c over unit seeds is (q − 1)q^(n−k−1) when c has valuation below n − k and 0 otherwise. That gives A19(iii), and for a coordinate subspace it gives the first moment q^−1 + … + q^−D with D the number of basis exponents below n − k, the Durfee number of A27.

**R9, duality.** Let R be any finite-dimensional algebra with a functional λ such that λ(xy) is nondegenerate, h a unit, and C, N subspaces. With ⊥ taken for that form,

```math
\dim(hC\cap N)-\dim\bigl(C^{\perp}h^{-1}\cap N^{\perp}\bigr)=\dim C+\dim N-\dim R .
```

For complementary dimensions, h fails on (C, N) exactly when h^−1 fails on (C^⊥, N^⊥). With N = V this is A19(iv), and W† is the orthogonal complement of W for the form λ(xy). The proof uses only the identity (hC)^⊥ = C^⊥h^−1. It therefore holds in group algebras, in truncated polynomial algebras in several variables and in matrix algebras, and it fails once the form is not associative.

**R10, bijective evaluation.** The general-position identity A23 uses one property of a field: h ↦ hc is a bijection for c ≠ 0. A23, A24 and the bounds of A34(i) therefore hold verbatim for the left multiplications of any finite semifield, associative or not.

All families of strength 1 share the same first moment S\_1. The algebra enters at second order, through the lines U of W with ρ(U) < 2m. For the Krylov family these are the pairs u, v with a(Z)u = b(Z)v for polynomials a, b of degree below m.

## Mechanism 3: generic position

Statements valid over every field, and for seeds drawn from an arbitrary finite set, say that the polynomial f\_W(θ) = det(T\_θ B\_W) is not zero. They come from the module structure of Z and from degeneration, not from counting.

**R11, Plücker reading.** By Cauchy–Binet, f\_W(θ) is the pairing of the Plücker vector of T\_θ with that of W. A family is generically injective on every W exactly when its Plücker vectors lie in no hyperplane cut out by a decomposable vector. A4 is the stronger statement that they span the whole Plücker space, so that f\_W determines W.

**R12, degeneration to the shift.** The dimension of the span of the maximal minors of O\_k(Z, s) depends only on χ, is unchanged by the root scaling χ(t) ↦ c^n χ(t/c), and can only drop under specialization. Scaling by c → 0 sends every χ to t^n, so the shift has the smallest span among nonderogatory matrices. For the shift the minors are the Jacobi–Trudi determinants of the partitions in a k × (n − k) box, in the variables h\_i = s\_(i+1), and Schur functions are linearly independent. This proves A4 for every nonderogatory Z from two classical facts. A5(i), A6 and A16–A17 follow with the Schwartz–Zippel lemma.

**R13, capacity.** If the minimal polynomial of Z has degree d < n, the outputs of every seed satisfy one recurrence of order d. Then σ(W) ≤ d for every W and no seed is injective in dimension d + 1, which is A5(ii) and A12(2). This is the one place where invariant factors act as an obstruction and not as a formula.

**R14, the layers meet in a point count.** Over F\_q the number q^n · Pr\[fail on W\] is the number of F\_q-points of the hypersurface f\_W = 0. Three results evaluate it: Schwartz–Zippel gives at most k/q, Lang–Weil gives c/q + O(q^(−3/2)) with c the number of rational absolutely irreducible components, and R2 gives it exactly. For k = 2 the form f\_W is quadratic and the count is classical, for every Z:

| dim(W + ZW) | Condition | Pr\[fail on W\] |
| --- | --- | --- |
| 4 | none | 1/q + 1/q² − 1/q³ |
| 3 | W contains an eigenvector of Z | 2/q − 1/q² |
| 3 | W contains no eigenvector | 1/q |
| 2 | Z restricted to W has two eigenvalues in F\_q | 2/q − 1/q² |
| 2 | Z restricted to W has an irreducible characteristic polynomial | 1/q² |
| 2 | Z restricted to W is one Jordan block | 1/q |
| 2 | Z restricted to W is scalar | 1 |

The Schwartz–Zippel bound k/|S| of A5(i) is sharp to first order. If W is spanned by k eigenvectors, f\_W is a product of k linear forms and the failure probability is 1 − (1 − 1/q)^k.

Over a fixed field neither the generic layer nor the counting layer implies the other: the first and the third row of the obstruction table are the two examples. Counting over all extensions F\_(q^e) does imply the generic statement, because a failure probability below 1 exhibits a good seed.

## Mechanism 4: symmetry and conservation

Counting bounds failure from above. Lower bounds, and the statement that a family is optimal, come from a conservation law.

**R15, conservation.** A fixed k × n matrix of rank k is injective on exactly q^(k(n−k)) of the subspaces of dimension k. For every distribution on k × n sketches the average over W of the failure probability is therefore at least

```math
\kappa(q,n,k)=1-\frac{q^{k(n-k)}}{\binom{n}{k}_{q}}=1-\prod_{j=1}^{k}\frac{1-q^{-j}}{1-q^{-(n-k+j)}} ,
```

with equality when every sketch has full rank. No random sketch has worst-case failure below κ, and uniform full-rank matrices attain it. This is the sketch analogue of A25, and A25 and A34(iii)–(iv) are the same argument for the pair (column space, null space).

**R16, conservation for flags.** A nested full-rank sketch is in general position with a fixed proportion of the flags W\_1 < … < W\_r. The worst-case failure of the rank profile is at least

```math
1-\prod_{i=1}^{r}\frac{1-q^{-1}}{1-q^{\,i-n-1}}\ \xrightarrow[n\to\infty]{}\ 1-(1-1/q)^{r}.
```

The Hankel benchmark of A9 is the limit of this floor. It is the best possible worst case for large n, not only a point of comparison.

**R17, uniform loss.** In A26(b) the vector w = v − S(Av) is uniform on the null space because, given Av, the vector v is uniform on a coset of the null space (P1 on fibres) and S(Av) depends on v only through Av. What a homomorphism destroys is uniformly distributed and independent of what it keeps.

Families differ only in how they spread failure over the subspaces W. For the Krylov family with irreducible χ the mean over W is exactly κ + (1 − κ)/q^n, and the worst W stays below the first moment (1 − q^−k)/(q − 1).

## Dependence and simultaneous preservation

Preservation events under one seed are dependent in general. Six rules say when they are independent and what survives when they are not.

**R18, kill events correlate positively.** Pr\[U₁ and U₂ both killed\] = q^(−ρ(U₁ + U₂)), which is at least the product of the two kill probabilities. Equality holds exactly when ρ(U₁ + U₂) = ρ(U₁) + ρ(U₂).

**R19, injectivity events have no fixed sign.** For q = 2, n = 4 and irreducible χ, the covariance of "injective on W₁" and "injective on W₂" is negative for 185 of the 595 pairs of planes, zero for 180 and positive for 230. For several subspaces under one seed only the union bound is general.

**R20, independence across primary components.** If W₁ and W₂ lie in different primary components of Z, the seed splits into independent uniform parts by the Chinese remainder theorem, and events on W₁ are independent of events on W₂.

**R21, two-sided events and recovery.** Let L and R carry independent seeds and let A have rank r. If the sketch size k is at least r, then rank(LAR) = r exactly when rank(LA) = r and rank(AR) = r, the two events are independent, and the failure polynomial is a product f(s)·f′(s′). For k < r the top-rank event is in general not a product of one-sided events. Preserved and lost rank always add up: for the reconstruction Â of A15,

```math
\operatorname{rank}(A-\hat A)=\operatorname{rank}A-\operatorname{rank}(LAR),
```

so a uniform probe exposes a wrong Â with probability exactly 1 − q^(−(rank A − rank LAR)). This sharpens A15(vi).

**R22, rank profile.** Let P\_1, …, P\_r be the leading minors.

- One-sided. For any flag W\_1 < … < W\_r and any nested family of strength 1, some O\_i fails to be injective on W\_i with probability at most r/q. For r = 2 the sharp bound is 1 − (1 − 1/q)², attained by Krylov flags.
- Two-sided, under the hypotheses of A8(ii):

```math
\Pr\bigl[P_i=0\ \text{for some}\ i\le r\bigr]\ \le\ \frac{q^{r}-1}{(q-1)\,q^{\operatorname{rank}A}}+\frac{r}{q}\ <\ \frac{1}{q-1}+\frac{r}{q}.
```

- A8(ii) gives 2r/(q − 1) for the same event. Surplus rank of A removes the first term.
- Exactly, Pr\[P\_1 = 0\] = q^−ρ + (1 − q^−ρ)/q with ρ = rank A, for every Z and Z′.
- For r ≥ 3 the benchmark (1 − 1/q)^r is not a lower bound for the success of every flag: for q = 5, n = 4, r = 3 the worst flag has 316 good seeds against a benchmark of 320.

**R23, simultaneous readout.** One seed returns the minimal polynomials of x\_1, …, x\_t all at once with probability

```math
\prod_{p}\ \sum_{J\subseteq I_p}(-1)^{|J|}\,q^{-\dim\sum_{i\in J}L_{i,p}} ,
```

where p runs over the irreducible factors, I\_p is the set of i with p dividing μ\_(x\_i), and L\_(i,p) is the F\[Z\]-span of (μ\_(x\_i)/p)(Z)x\_i. For nonderogatory Z this is the product of 1 − q^(−deg p) over the primes dividing some μ\_(x\_i). A2(5) is the case t = 1.

## The family as a tensor: three cuts, wires and order

A linear family is a tensor with three legs: parameter, input and output. The notions used below are standard. The three cut ranks are the flattening ranks of the tensor, restriction and its monotones belong to Strassen's theory of the asymptotic spectrum (1988), and the Hall bound h is the noncommutative rank of a space of matrices (Ivanyos, Qiao and Subrahmanyam 2016). The reading sharpens this report in five places, R24 to R28. An unreviewed preprint of 24 November 2026, *Euclidean geometry in the asymptotic spectrum of tensors*, uses the same vocabulary and suggested the averaging device of R27. None of its theorems is used here.

| This report | Tensor language |
| --- | --- |
| Linear family T : Θ × X → Y | Tensor on three sites: parameter, input, output |
| Restricting inputs to W and reading outputs modulo N | A restriction by local linear maps, under which a monotone can only fall |
| ρ\_N(W) | Flattening rank across the cut parameter ∣ input, output |
| Output rank σ\_N(W) = dim((Σ\_θ T\_θ W + N)/N) | Flattening rank across the cut output ∣ parameter, input |
| ι\_N(W) = dim W − dim ⋂\_θ K\_θ(W, N) | Flattening rank across the cut input ∣ parameter, output |
| g(W) | Largest rank of a slice; not a flattening rank |
| Uniform m × k matrices | Two wires leaving the parameter site, of dimensions k and m |
| Krylov family with squarefree χ and all n rows | One n-valued label shared by the three sites, over a splitting field |
| Stacked seeds, block inputs, parallel inputs | Product with a wire parameter–output, parameter–input, input–output |

**R24, three cuts and the Hall bound.** The restricted family has three cut ranks, ρ\_N(W), ι\_N(W) and σ\_N(W). Each adds over direct sums, multiplies over Kronecker products and is unchanged by field extension. With h(W) the minimum over U ≤ W of dim W − dim U + σ\_N(U), and g taken over the field named,

```math
g_{\mathbb{F}_q}(W)\ \le\ g_{\overline{\mathbb{F}}}(W)\ \le\ h(W)\ \le\ \min\bigl(\dim W,\ \sigma_N(W)\bigr).
```

Each inequality can be strict, and each strict case is one kind of obstruction.

- **Small field.** On the F₂ instance of the obstruction table the cut ranks are (ρ, ι, σ) = (4, 3, 3) over F₂ and over F₄ and h = 3, yet g = 2 over F₂ and 3 over F₄.
- **Singular space of matrices.** The alternating 3 × 3 matrices have cut ranks (3, 3, 3) and h = 3, yet g = 2 over every field.
- **Deficient subspace.** Some U has σ\_N(U) < dim U. The capacity obstruction R13 is the case U = W, and a common kernel is the case of a line.

So no function of the three cut ranks decides preservation, and ι\_N(W) = dim W exactly when no line of W is killed by every member. By R2 the rank ρ on all subspaces of W does decide it. For a nonderogatory Krylov family with N = 0, A5(i) gives g = h = dim W over an extension field.

**R25, no merged invariant.** Let φ be a function of the triple (ρ, ι, σ) that adds over direct sums, multiplies over Kronecker products and equals 1 on a tensor of rank one. Then φ is ρ, ι or σ. The geometric mean of two cut ranks, the warning example of the preprint's Section 1.1, fails additivity: ranks (2, 1) and (1, 2) give √2 + √2, their direct sum gives 3. The three cut ranks therefore cannot be merged, and a further invariant of this kind must see more of the tensor than its cut ranks. The preprint's main theorem asserts that such invariants exist over every field; that claim is not used here.

**R26, reuse by wires and stacked seeds.** A family can be reused in three ways, one per wire. Each multiplies exactly the two cut ranks whose cuts the wire crosses.

| Reuse | Operation | (ρ, ι, σ) becomes |
| --- | --- | --- |
| Stack d seeds (wire parameter–output) | x ↦ (T\_θ₁ x, …, T\_θd x) | (dρ, ι, dσ) |
| Spread over c inputs (wire parameter–input) | (x₁, …, x\_c) ↦ T\_θ₁ x₁ + … + T\_θc x\_c | (cρ, cι, σ) |
| Replicate on s inputs (wire input–output) | (x₁, …, x\_s) ↦ (T\_θ x₁, …, T\_θ x\_s) | (ρ, sι, sσ) |

For stacked seeds the relative kernel is the intersection of the d kernels, and R2 holds with dρ in place of ρ:

```math
\Pr\Bigl[\,\bigcap_{j\le d}K_{\theta_j}(W,N)=0\Bigr]=\sum_{U\le W}(-1)^{\dim U}\,q^{\binom{\dim U}{2}}\,q^{-d\,\rho_N(U)} .
```

On the whole space this probability is known. For full sketches it is the probability that d vectors generate the space under Z, Theorem 5 of [Brent, Gao and Lauder 2003](https://doi.org/10.1137/S089548010139388X). For n = d·m it is given by the number of splitting subspaces, counted by [Chen and Tseng 2013](https://doi.org/10.1016/j.ffa.2013.05.006) (not read in full) for irreducible χ and related to the probability by [Aggarwal and Ram 2022a](https://doi.org/10.1016/j.ffa.2021.101982), who also treat the shift. Test E46 reproduces both as exact fractions. Stacking seeds is the blocking of the block Wiedemann method, which also works over F₂ ([Harrison, Johnson and Saunders 2016](https://doi.org/10.1016/j.jsc.2015.06.005)). The law on a proper subspace W and for relative kernels is what this report adds.

- **Recoverability.** Some stack is injective on W exactly when ι\_N(W) = dim W. The least such d then lies between k/g and k − g + 1, with k = dim W and g the largest rank of one member on W. If ι\_N(W) < dim W every stack fails. R36 gives the least cost of a recovering stack. R37 extends the law to independent copies of any random sketch.
- **Rows against seeds.** For a Krylov sketch the rank ρ of the line through x is min(m, d\_x). More rows cannot push the kill probability of x below q^(−d\_x); d seeds push it to q^(−d·min(m, d\_x)). For q = 3, χ = t(t − 1)(t − 2)(t² + 1) and a W of dimension 3 containing two eigenvectors, one seed fails with probability 19/27 on 3 rows and 49/81 on 4 or 5 rows. Two seeds of 3 rows fail with probability 491/2187, about 0.2245.
- **Small fields.** On the F₂ instance where all 16 seeds fail, two stacked seeds are injective with probability 33/64 and three with 777/1024. On the F₂ flag with no good seed, 624 of the 1,024 pairs of seeds give a full rank profile.
- **Stack against extension field.** d seeds over F\_q and one seed over F\_(q^d) use the same number of random field elements and of outputs. Whenever the extension seed is injective on the extended subspace, the stack is injective on W. On the F₂ instance 96 of 256 seeds over F₄ succeed, against 132 of 256 pairs over F₂.

A stack differs from repetition. A15(iii) repeats independent attempts and keeps the best; a stack reads all d seeds as one sketch and fails only if a nonzero vector is killed by every one.

**R27, conservation for pairs.** The preprint averages over the orbits of pairs of subspaces (its Section 11.1.1). The same device extends R15 from single subspaces to pairs. For every distribution on k × n sketches, the mean over the pairs (U, V) with dim(U ∩ V) = k − r of the probability that both are preserved is

```math
\Pr[\operatorname{rank}=k]\cdot\bigl(1-\kappa(q,n,k)\bigr)\prod_{j=1}^{r}\bigl(1-q^{-j}\bigr).
```

Given that U is preserved, V is preserved on average with the probability that a uniform r × r matrix is invertible. For uniform full-rank sketches and n ≥ 2k the two events are positively correlated at every distance r < k and negatively correlated at r = k. For two-row Krylov sketches of a matrix without eigenvalue in F\_q the same signs are proved (R29), and the one three-row family tested shows them on average. This orders the mixed signs of R19: the 315 adjacent pairs of planes there split 45, 90 and 180 into negative, zero and positive covariance, and the 280 complementary pairs split 140, 90 and 50.

**R28, sign variation for windows.** The windows of one sequence have a non-linear parameter set, so counting does not apply. They form a Krylov sequence one exterior power up: Δ\_W(m) = v (∧^k Z)^m p\_W, where v and p\_W are the Plücker vectors of O\_k(Z, s) and of W. This gives A29(i), and A29(ii) is the nonsingularity of the Krylov matrix of a cyclic vector. Over an ordered field more is true. Let Z have positive eigenvalues, in increasing order, with distinct products ξ\_I, and let the seed be cyclic. In the eigenbasis Δ\_W(m) = Σ\_I a\_I ξ\_I^m, where a\_I is a positive multiple of ∏\_(i∈I) s\_i · \[B\_W\]\_I. By Descartes' rule of signs in Laguerre's form, the number of failing shifts is at most the number of sign changes in the a\_I, listed by increasing ξ\_I. A31(iii) is the bound N − 1 on that number. A subspace whose coefficients a\_I all have one sign fails at no window.

The rule needs an ordered field. The Pascal matrix at the centre of the preprint's crossing identity is the Krylov matrix of a unipotent Jordan block with seed e₀. Over Q its minors are nonzero exactly when the column set is entrywise at most the row set. Modulo 2, 738 of those minors of order at most 3 vanish for n = 8.

**A check of A37.** As transcribed in the known values, with n factors in the generating function, A37 fails for every tested γ of order between n and 2n − 2. For p = 7, γ = 2 and n = 3 the entry u\_1 = 1 + 2 + 4 is zero. The statement held in every test for order at least 2n − 1, and with k factors in place of n it held for order at least n. R54 proves both observations from the principal specialization: with n factors the minors of order k are all nonzero exactly when the order of γ is at least 2n − k, and with k factors whenever it is at least n. The transcription should be compared with Section 11 of the proof.

**What does not transfer.** Three parts of the preprint were examined and yield nothing here.

- **Euclidean prices.** No consequence for a preservation law was found. The families here are shared labels and wires, and between those the three cut ranks decided every comparison tried.
- **Field extension.** Invariants of the asymptotic spectrum do not change under field extension (the preprint's Lemma 2.3), so they cannot see the small-field boundary. R26 shows that its repair is a wire.
- **Strict inequality on the Grassmannian.** The preprint's Lemma 11.3 needs a target without Euclidean cubes. Probabilities live in a Hilbert space, where only the non-strict form holds, and that form is the union bound.

The preprint is unreviewed. R24 to R28 use its vocabulary and two of its proof devices only. Each is proved in the [Proofs tab](proofs.md) or tested here, and none depends on its theorems.

## Inheritance and levels: predicting success and failure

The balance behind R29 is one case of an identity that holds for every matrix, the star law (R30). It turns one observed outcome into exact odds for other subspaces (R31) and fixes the dependence by distance for any number of rows (R32). It also shows how little the position of a subspace predicts compared with the seed (R33). With Möbius inversion it recovers the whole law of the kernel from the preservation probabilities (R34).

**R29, signs for two-row sketches.** For Krylov sketches with two rows the signs of R27 are a theorem. Let n ≥ 4 and let Z have no eigenvalue in F\_q; an irreducible characteristic polynomial is one such case. Let p\_U be the probability that the sketch is injective on the plane U, let p̄ and v be the mean and the variance of p\_U over all planes, and let d₁ and d₂ be the numbers of planes adjacent to and disjoint from a given plane. The mean covariance of two preservation events, over adjacent pairs and over disjoint pairs, is

```math
\overline{\operatorname{Cov}}_1=\bar p\,\bigl(1-q^{-1}-\bar p\bigr)+\frac{q+1}{d_1}\,v\ >0,
\qquad
\overline{\operatorname{Cov}}_2=\bar p\,\bigl((1-q^{-1})(1-q^{-2})-\bar p\bigr)-\frac{q}{d_2}\,v\ <0 .
```

Both hold for uniform seeds and for uniform nonzero seeds. The derivation is Kareem Ibrahem's, given for irreducible χ; it uses only that Z has no eigenvalue in F\_q. The deviation δ\_U = p\_U − p̄ sums to zero over the planes through any line, because every nonzero input is killed with the same probability and every nonzero seed gives a sketch of rank 2. So δ is an eigenvector of the adjacency of planes with its least eigenvalue −(q + 1), and of the disjointness relation with eigenvalue q. With the pair law R27 this gives the two formulas. The signs follow from (1 − q^−1)(1 − q^−2) < p̄ < 1 − q^−1, which holds exactly when n ≥ 4.

For uniform seeds p̄ = (1 − q^−1)(1 − q^−2)/(1 − q^(1−n)) for every such Z. For irreducible χ also v = f(1 − f)(q − 1)²/q⁶, where f = (q² − 1)/(q^(n−1) − 1) is the proportion of planes of the form ⟨x, Zx⟩. These planes are preserved with probability 1 − q^−1 and all others with probability (1 − q^−1)(1 − q^−2).

The bound n ≥ 4 cannot be lowered: for n = 3 the mean covariance of adjacent planes is 0 for uniform seeds and −q/(q² + q + 1)² for uniform nonzero seeds. If Z has an eigenvalue in F\_q, or the sketch has three rows, the balance over lines fails and this proof does not apply; R32 covers both cases.

**R30, star law.** Let S be any k × n matrix over F\_q with kernel K, and let T be a subspace of dimension j ≤ k. The number of k-subspaces U through T on which S is injective is

```math
\#\{\,U\supseteq T:\ S\ \text{injective on}\ U\,\}=q^{(k-j)(n-k)}\cdot\bigl[\,S\ \text{injective on}\ T\ \text{and}\ \operatorname{rank}S=k\,\bigr].
```

So for every sketch distribution the preservation probabilities through T sum to q^((k−j)(n−k))·Pr\[T preserved and rank k\]. The balance over lines of R29 is the case j = 1, k = 2. Three rules follow for every single sketch.

- **Success is inherited at a fixed rate.** If T is preserved and S has rank k, a random U through T is preserved with probability φ(k − j)φ(n − k)/φ(n − j), where φ(r) is the product of 1 − q^−i over i ≤ r. Only the risk of the k − j new dimensions remains; for j = k − 1 the value is (1 − 1/q)/(1 − q^(k−n−1)).
- **Failure is inherited with certainty.** If T fails, every subspace that contains T fails. If T has dimension k − 1 and is preserved, T + ⟨y⟩ fails exactly when y lies in the hyperplane T + K.
- **Pencil rule.** Among the q + 1 subspaces between T of dimension k − 1 and W of dimension k + 1, exactly one fails or all fail. The determinant is affine along the pencil, so two of its values locate the failing member at a = −Δ(0)/Δ(∞).

Hence no sketch with k rows preserves a whole pencil. Two failures on a pencil force all q + 1, and one success with one failure certifies the other q − 1 members. Averaged over pencils, exactly one member fails with probability p̄(q + 1)/q.

**R31, lift law.** Let (U, V) be a uniformly random pair of k-subspaces at distance r, drawn independently of the sketch, and let p̄ = Pr\[rank k\]·(1 − κ) be the mean preservation probability. For every sketch distribution with Pr\[rank k\] > 0,

```math
\Pr[V\ \text{preserved}\mid U\ \text{preserved}]=\varphi(r),\qquad
\Pr[V\ \text{fails}\mid U\ \text{fails}]=1-\frac{\bar p\,\bigl(1-\varphi(r)\bigr)}{1-\bar p},\qquad
\operatorname{corr}=\frac{\varphi(r)-\bar p}{1-\bar p}.
```

The first value depends on neither the distribution nor n nor k. The correlation is positive for every r < min(k, n − k), of order q^−r, and negative at the largest distance when the rank is full. The table gives the values for Krylov sketches with q = 2, n = 6, k = 3 and irreducible χ, where p̄ = 56/155 ≈ 0.361.

| Distance r | Pr\[V preserved\] after a success at U (base 0.361) | Pr\[V fails\] after a failure at U (base 0.639) | Correlation |
| --- | --- | --- | --- |
| 1 | 0.500 | 0.717 | +0.217 |
| 2 | 0.375 | 0.646 | +0.021 |
| 3 | 0.328 | 0.620 | −0.052 |

The dependence has two sources. The ratio Pr\[both\]/p̄² equals 1/Pr\[U ∩ V is preserved\] times the product of 1 − q^−i for n − k < i ≤ n − k + r: inheritance through the meet, then a slight competition between the remaining parts. For disjoint subspaces only the competition is left.

The pooled covariance p̄(φ(r) − p̄) splits into the mean covariance over the pairs, which is the effect of the seed, and the autocovariance of the map U ↦ p\_U, which is the effect of position.

**R32, level law.** For a subspace T of dimension j let π\_j(T) be the probability that the sketch is injective on T and has rank k. Let w\_j be the variance of π\_j over all j-subspaces, so that w\_k = v is the variance of p\_U. For every sketch distribution the mean covariance at distance r is

```math
\overline{\operatorname{Cov}}_r=\bar p\,\bigl(\varphi(r)-\bar p\bigr)-\frac{1}{G_k\,d_r}\sum_{j=\max(1,\,k-r)}^{k}(-1)^{\,j-k+r}\,q^{\binom{j-k+r}{2}}\binom{j}{k-r}_{\!q}\,q^{2(k-j)(n-k)}\,G_j\,w_j ,
```

where G\_j is the number of j-subspaces and d\_r the number of k-subspaces at distance r from a given one. Dependence at distance r is therefore decided by how unevenly the family treats subspaces of dimension k − r and above. If every irreducible factor of χ has degree at least k, a Krylov sketch treats all lines alike and w\_1 = 0.

- **Two rows.** R29 is the case k = 2, w\_1 = 0. When Z has an eigenvalue the formulas of R29 gain one term each: −q^(2n−5)·w\_1/(\[n − 1, 1\]·\[n − 2, 1\]) at distance 1 and +q^(2n−8)(q + 1)²·w\_1/(\[n − 1, 1\]·\[n − 2, 1\]·\[n − 3, 1\]) at distance 2. They reproduce the three eigenvalue cases of E31 exactly.
- **Three rows.** If every irreducible factor of χ has degree at least 3 and n ≥ 6, the mean covariance is positive at distances 1 and 2 and negative at distance 3, for uniform and for nonzero seeds.
- **Any number of rows, irreducible χ.** Every w\_j has a closed form, so each mean covariance is an explicit rational number. For q = 2 the values are 1/32 and −3/128 (k = 2, n = 4); 1737/34720, 139/27776 and −1911/158720 (k = 3, n = 6); 53627/944880, 1001043/61732160, 5927/6047232 and −183695/32251904 (k = 4, n = 8). The signs are positive below distance k and negative at distance k in all 1,820 cases with q ≤ 16, k ≤ 8 and 2k ≤ n ≤ 2k + 12.

The closed forms come from a duality between seeds and subspaces. The sum of π\_j(T)² over T is G\_j times the probability that two independent sketches both preserve one random j-subspace, and that probability depends only on the distance between the two kernels. For irreducible χ the kernels of the seeds σ and ρσ are at distance min(deg ρ, k), where deg ρ is the degree of ρ as a rational function of a root of χ; by B21 there are q^(2d−1)(q² − 1) elements of degree d.

**R33, risk map.** Before a seed is drawn, the position of U relative to Z fixes p\_U through the dimensions D\_k(T) of T + ZT + … + Z^(k−1)T for the subspaces T of U (A10). Three positions have a closed value for every k.

| Position of U | p\_U |
| --- | --- |
| Generic, D\_k(U) = k² | φ(k) |
| Krylov subspace spanned by x, Zx, …, Z^(k−1)x, with d\_x ≥ 2k − 1 | 1 − 1/q |
| Invariant, Z cyclic on U with minimal polynomial μ | product of 1 − q^(−deg p) over the irreducible p dividing μ |

The anchors follow no simple order: Krylov subspaces lie above the generic value, the multiples of a subfield below it. For three rows, q = 2, n = 6 and irreducible χ there are nine types. The value of p\_U runs from 7/32 for the nine multiples of the subfield F\_8 to 1/2 for the 63 Krylov subspaces, around a mean of 56/155.

Position predicts little. The variance of p\_U is 0.2% to 0.9% of the variance of an outcome in the four families with irreducible χ that were computed, and 2% to 3% in three families with small invariant subspaces. One neighbour at distance 1 explains 3% to 7%. The strong predictors are the exact rules of R30.

**R34, the kernel law from the preservation probabilities.** Let S be a random k × n matrix with any distribution. The preservation probabilities p\_U of all k-subspaces determine the law of its kernel on the matrices of rank k, and the probability of rank deficiency:

```math
\Pr[\ker S=K,\ \operatorname{rank}S=k]=q^{-k(n-k)}\sum_{\dim U=k}\ \prod_{l=1}^{\dim(U\cap K)}\bigl(1-q^{\,l}\bigr)\;p_U ,\qquad
\Pr[\operatorname{rank}S<k]=1-q^{-k(n-k)}\sum_{\dim U=k}p_U .
```

The statement and its proof are Kareem Ibrahem's. The star law R30 turns the p\_U into Pr\[T preserved and rank k\] for every T of dimension at most k, and Möbius inversion (R2) turns these into Pr\[T ⊆ ker S and rank k\]. For n ≤ 2k one takes T = K, and for n > 2k the same argument runs on orthogonal complements. The product form of the coefficients, added here, is the q-binomial theorem.

- **The marginals fix the joint law.** The outcomes on all k-subspaces are a function of the kernel. So the p\_U determine every joint probability, for example Pr\[U and V both preserved\] for each single pair; R27, R31 and R32 give averages of these.
- **Realizable maps.** A function p on the k-subspaces is the preservation map of some random matrix exactly when the first formula is nonnegative for every K and q^(−k(n−k)) times the sum of the p\_U is at most 1. A constant map is realizable exactly up to the value 1 − κ.
- **What p cannot see.** It determines neither S beyond its kernel nor the kernels of the rank-deficient matrices, only their total probability. R37 recovers these kernels from the subspaces of lower dimension.

The uniqueness is classical in another language. Complementary subspaces are opposite vertices of a spherical building, and the squares of the eigenvalues of oppositeness graphs are powers of q (Brouwer 2010). For this relation the singular values are q^(k(n−k) − j(n+1−j)/2) with 0 ≤ j ≤ min(k, n−k), so the matrix is invertible (Glasby, Ihringer and Mattheus 2023).

**The recovery is stable.** The smallest singular value is q^(e(E−1)/2) ≥ 1, with e = min(k, n−k) and E = max(k, n−k). An error of Euclidean size ε in the vector of the p\_U therefore moves the recovered kernel law by at most ε·q^(−e(E−1)/2), so the error is never amplified.

## Windows of one sequence over the integers

For integer data the failing shifts of one sequence are periodic from a point on, with a computable period and computable failing classes (R48). Whether the finitely many remaining failing shifts can be computed is open: it is the Skolem problem for the window sequence. R35 states what follows if Hypothesis S of the AARD known values holds. The hypothesis had no proof when this section was written; the addition of 15 December 2026 records the Lean proofs posted since. It implies that the Skolem problem for integer sequences is decidable. In the reviewed literature that is proved up to order 4 only, and beyond it under conjectures: for simple sequences under the Skolem conjecture and the p-adic Schanuel conjecture ([Bilu and others 2022](https://arxiv.org/abs/2204.13417) (not read in full)), and in general under a strengthening of Cramér's conjecture, according to the abstract of [Luca, Ouaknine and Worrell 2026](https://arxiv.org/abs/2607.15510) (not read in full). Every statement below that uses the bound θ is conditional on the hypothesis.

**R35, failing shifts for integer data, conditional on Hypothesis S.** Let Z and the seed s have integer entries, let W be a subspace of Q^n of dimension k, and let E(W) be the set of shifts m at which the window O\_k(Z, sZ^m) fails on W. By R28 the sequence Δ\_W(m) is an integer linear recurrence of order N, the number of k-element subsets of {1, …, n}. Assume Hypothesis S, which gives computable bounds θ = θ(N, M) and ψ = ψ(N), where M bounds the coefficients of the recurrence and its first N terms. Then

```math
E(W)=\{\,m\le\theta:\ \Delta_W(m)=0\,\}\ \cup\ \{\,m>\theta:\ m\bmod\psi\in R\,\},
```

where R is the set of residues modulo ψ of the failing shifts in (θ, θ + ψ\].

- **Computable (A32(a), conditional).** The formula lists E(W) from the windows at shifts 0 to θ + ψ. Beyond θ one observed outcome fixes the outcome on its whole class modulo ψ.
- **Bounded (A32(b), conditional).** If Z is invertible, the seed is cyclic and no quotient of two of the N products ξ\_I is a root of unity, then R is empty: every failing shift is at most θ.
- **A finite certificate (conditional).** Every window is injective on W exactly when the windows at shifts 0 to θ are.
- **Simultaneous preservation.** For subspaces W\_1, …, W\_t the shifts at which one window preserves all of them are the complement of the union of the E(W\_j). This set is computable under the hypothesis. Whether it is empty is decidable without any hypothesis, by the identity test of R46.
- **One prime excludes periodic failure.** Let χ be primitive modulo a prime p, with s not zero modulo p. By A30(iii) an arithmetic progression of failing shifts has modulus at least (p^n − 1)/F, where F = (p^k − 1)(p^(n−k) − 1)/(p − 1); this exceeds p − 1. So if p > ψ, then under the hypothesis R is empty for every W of dimension k. R49 proves the same without Hypothesis S, with a computable multiple G of the period in the place of ψ.
- **Real spectrum.** If Z is invertible with only real eigenvalues, every parity class of shifts fails entirely or contains at most N − 1 failing shifts. This extends R28 to eigenvalues of both signs and to repeated products.

Two parts need no hypothesis and are checked in test E37: the bound on the modulus of a progression, which follows from A30(iii) alone, and the real case, which follows from the rule of signs. Hypothesis S does not specify θ and ψ, so the statements that involve them are not tested. R46 to R50 remove the hypothesis from the period, from the whole failing classes, from the test for simultaneous preservation and from the exclusion of periodic failure. It remains in the bound θ. R84 writes R35 out with the explicit θ of item C32 and with the period L of R48.

## The cost of recovery by stacking

The cheapest stack that recovers a subspace is a minimum-cost cover of a polymatroid, so the weighted problem can be written as a minimum over recovering stacks (R36). Greedy choice solves it for members of rank one, a matching number gives the least size for rank two, and from rank three on it contains exact cover by 3-sets. For linear families priced by class, one Möbius sum decides which stacks recover.

**R36, the cost of recovery.** Take a finite collection of members T with costs c(T) > 0, and let W have dimension k. A set S of members recovers W when the kernels of its members meet W only in 0. The two quantities below were defined by Kareem Ibrahem:

```math
d^*(W,\mathcal T)=\min\Bigl\{\,|S|:\ W\cap\bigcap_{T\in S}\ker T=0\Bigr\},\qquad
C^*(W,\mathcal T)=\min\Bigl\{\,\sum_{T\in S}c(T):\ W\cap\bigcap_{T\in S}\ker T=0\Bigr\}.
```

Both minima exist exactly when ι(W) = k, the criterion of R26. Order and repetition in a stack do not matter, so sequences reduce to sets, and an optimal set has at most k members. With unit costs C\* = d\*, and everything holds for relative kernels too.

- **A polymatroid cover.** Let f(S) = k − dim(W ∩ ⋂ ker T), the intersection over the members T of S. It is the dimension spanned on W by the rows of the members of S, and it is monotone and submodular. So C\* is the least cost of a set with f(S) = k.
- **Price bound.** For every nonzero U ≤ W, C\* ≥ dim U · min c(T)/rank(T|U), the minimum over the members of positive rank on U. With unit costs and U = W this is the bound k/g of R26.
- **Greedy choice.** Add each time the member with the largest gain in f per unit cost. The result costs at most (1 + 1/2 + … + 1/g)·C\*, where g is the largest rank of a member on W (Wolsey 1982). For g = 3 the factor 11/6 is approached.
- **Rank one.** If every member has rank at most 1 on W, the greedy choice is optimal, and C\* is the cost of a cheapest basis of rows.
- **Rank two.** If every member has rank at most 2 on W, then d\* = k − ν. Here ν is the largest number of members of rank 2 whose row spaces are independent, a linear matroid matching, which is computable in polynomial time (Lovász 1980).
- **Rank three.** For lists of members with three rows, the question d\* ≤ k/3 contains exact cover by 3-sets, which is NP-complete (Karp 1972). No formula of the kind above can be expected for arbitrary lists. The reduction uses coordinate maps chosen freely, so it proves nothing about stacks of Krylov sketches, for which R42 gives the least number of seeds on the whole space.

**Linear families priced by class.** Let the collection be the union of J linear families over F\_q, with cost c\_j for each member of family j. By R26, a stack with d\_j members of family j recovers W for the fraction

```math
P_d(W)=\sum_{U\le W}(-1)^{\dim U}\,q^{\binom{\dim U}{2}}\,q^{-\sum_j d_j\,\rho_j(U)},\qquad
C^*(W,\mathcal T)=\min\Bigl\{\,\sum_j c_j d_j:\ P_d(W)>0\Bigr\}
```

of the choices, which gives the second formula and the exact number of cheapest stacks. For one family d\* is the least d with P\_d(W) > 0. Drawing uniform members of one family until the stack recovers takes on average

```math
\mathbb E[D]=\sum_{0\ne U\le W}(-1)^{\dim U-1}\,q^{\binom{\dim U}{2}}\,\frac{1}{1-q^{-\rho(U)}}
```

members.

- **Seeds against rows.** On the F₂ instance where every seed with 3 rows fails, d\* = 2 with 132 recovering pairs of 256, and E\[D\] = 104/35. Price Krylov sketches of 1 to 4 rows at a per seed and b per row. One seed needs 4 rows, and two seeds need 3: a seed with 1 row and a seed with 2 rows recover W in 64 of 256 pairs. So C\* = min(a + 4b, 2a + 3b).
- **Whole space.** For Krylov sketches with n rows and W the whole space, d\* is the number of invariant factors of Z. It is 1 exactly when Z is nonderogatory, in line with A5.

Test E38 checks every statement of R36 on small cases.

## The kernel law for every rank

The preservation probabilities of the subspaces of every dimension up to k determine the whole law of the kernel, rank-deficient sketches included. The law is recovered rank by rank from the top, with R34 as the first step (R37).

**R37, the kernel law rank by rank.** Let S be a random k × n matrix with any distribution, k ≤ n. Write p\_j(L) = Pr\[S injective on L\] for dim L = j ≤ k, and ν\_r(K) = Pr\[ker S = K\] for dim K = n − r. The p\_j of all dimensions determine every ν\_r, by a procedure due to Kareem Ibrahem:

1. R34 at rank k gives ν\_k from the p\_k.
2. Subtract the contribution of rank k from every lower level.
3. Apply R34 at rank k − 1 to what is left at level k − 1, and repeat down to rank 0.

In closed form the result is

```math
\nu_r(K)=\sum_{j=r}^{k}\ \sum_{\dim L=j}(-1)^{i}\,q^{\binom{j-r+1}{2}-(n-r)j}\ \prod_{e=j-r+1}^{i}\bigl(q^{e}-1\bigr)\;p_j(L),\qquad i=\dim(K\cap L).
```

A sketch of rank r is injective on no subspace of dimension above r. So level j receives contributions from the ranks r ≥ j only, and the system is block triangular with the matrices of R34 on its diagonal. Once the ranks above r are subtracted, level r holds Pr\[U preserved and rank S = r\], which R34 at rank r turns into ν\_r.

The closed form is added here. It follows from Möbius inversion (R2), applied below and above, and the q-binomial theorem; its terms with j = r are R34. The level sums P\_j = Σ\_L p\_j(L) alone give the law of the rank:

```math
\Pr[\operatorname{rank}S=r]=\sum_{j=r}^{k}(-1)^{j-r}\,q^{-\binom{j-r}{2}-r(j-r)-j(n-j)}\binom{j}{r}_{\!q}\,P_j .
```

For r = k this is the second formula of R34.

- **Subtraction without kernels.** The contribution of rank r to p\_j(T), for dim T = j < r, is q^(−(r−j)(n−r)) times the sum of Pr\[U preserved and rank S = r\] over the r-subspaces U ⊇ T. This is the star law R30 at rank r. So the defect of the star law, p\_j(T) − q^(−(k−j)(n−k)) Σ\_(U ⊇ T) p\_k(U), equals Pr\[T preserved and rank S < k\].
- **What each level sees.** ν\_r uses the levels j ≥ r only. The levels j₀ to k therefore determine the kernels of rank at least j₀, and of the lower ranks only the total probability. Level k alone is R34.
- **One-to-one.** The map from kernel laws to families (p\_j) is linear and invertible. Two random sketches have the same preservation probabilities in every dimension exactly when their kernels have the same law. A family (p\_j) comes from some random sketch exactly when p\_0 = 1 and the closed form is nonnegative for every K.
- **Stacks.** For every subspace T, m(T) = Pr\[T ⊆ ker S\] is a Möbius transform of the p\_j below T. Stacking independent sketches multiplies m, so a stack of two is injective on L with probability Σ\_(T ⊆ L) μ(0,T) m₁(T) m₂(T). With m in place of q^(−ρ), the law of R26 and the expected length of R36 hold for independent copies of any random sketch. Enough copies recover W exactly when each line of W is preserved with positive probability.
- **Stability.** An error of Euclidean size ε in the p\_j moves the recovered kernel law by at most A·ε. Here A² is the largest absolute row sum times the largest absolute column sum of the inverse, both finite sums in closed form. A is below 84 for all q, n and k, and the exact A is below 4.77 for q = 2 and below 3.13 for q = 3 in all cases with n ≤ 16.

Test E39 confirms the procedure, the closed form, the star subtraction and the rank law exactly on 104 distributions, all of which contain rank-deficient sketches, and the product rule on 433 stacks of two and 32 of three. The measured amplification lies between 1.02 and 1.71 in the 33 small cases computed. The factorization behind the closed form is the classical one for meet matrices (Lindström 1969; Wilf 1968).

## The law of the transformation itself

The marginals of the relative kernels do not determine the law of a random transformation. The probabilities that T − A is injective, taken over all fixed shifts A, do (R38).

**R38, relative kernels and shifted injectivity.** Let T be a random m × n matrix over F\_q with any distribution, and ν(B) = Pr\[T = B\]. The counterexample, the shifted observable and its proof are Kareem Ibrahem's.

**The obstruction.** The probabilities Pr\[T(U) ⊆ N\], over all subspaces U and N, carry the law of every relative kernel T⁻¹(N) ∩ W. They do not determine ν. GL₂(F₂) acts on the three nonzero vectors of F₂² as S₃. Taking T uniform on its three even elements, or uniform on its three odd elements, gives the same value for all 25 pairs (U, N).

**The shifted observable.** For m ≥ n and every fixed matrix A let p(A) = Pr\[T − A injective\]. Then p = ν ∗ f, the additive convolution of ν with the indicator f of full column rank, so the transforms multiply: p̂ = ν̂·f̂. At a matrix C of rank r

```math
\widehat f(C)=\sum_{d=r}^{n}\binom{n-r}{d-r}_{\!q}(-1)^{d}q^{\binom d2}q^{m(n-d)}=(-1)^{r}q^{\binom n2}\prod_{j=m-n+1}^{m-r}\bigl(q^{j}-1\bigr)\neq 0,\qquad \nu=\mathcal F^{-1}\!\bigl(\widehat p\,/\,\widehat f\,\bigr).
```

The sum follows from the Möbius identity for f and the orthogonality of characters. The product is the homogeneous q-binomial theorem of R37. No factor vanishes, so the p(A) determine ν.

The rest is added here.

- **Extent of the obstruction.** As linear functionals of ν the Pr\[T(U) ⊆ N\] have rank Σ\_r \[m,r\]\_q \[n,r\]\_q, against q^(mn) unknowns: 11 of 16 in the example, and 100 of 512 for 3 × 3 matrices over F₂. They see the transform of ν only summed over the matrices with a given column space and row space. They determine ν exactly when q = 2 and min(m, n) = 1. A fixed matrix is still determined up to a nonzero scalar.
- **Inverse without characters.** ν(B) = Σ\_A g(rank(A − B))·p(A), with g(s) = q^(−C(n,2)) Σ\_(d ≤ n−s) (−1)^d q^(−d(n−d)) \[n−s, d\]\_q / Π\_(m−n < j ≤ m−d) (q^j − 1). For 2 × 2 matrices over F₂, g is −1/12, −1/12 and 1/6 at ranks 0, 1 and 2.
- **Number of shifts.** The p(A) add up to the number of full-rank matrices. So q^(mn) − 1 of them suffice, and fewer than q^(mn) − 1 probabilities of any events cannot determine every law.
- **Stability.** The singular values of ν ↦ p are the |f̂(C)|, and the smallest is q^C(n,2). An error of Euclidean size ε in p moves ν by at most ε·q^(−C(n,2)), so it is never amplified.
- **Every rank event.** For any m and n, the transform of the indicator of rank k is q^C(k,2) times an integer congruent to (−1)^k modulo q, so it never vanishes. For the eigenvalues of the scheme of bilinear forms, the affine q-Krawtchouk polynomials, the absence of integral zeros is Theorem 6.1 of Chihara and Stanton (1990), in the parameter ranges treated there; the congruence gives it for every m and n. Hence for every set S of ranks, other than the empty set and the set of all ranks, the probabilities Pr\[rank(T − A) ∈ S\] determine ν. Injectivity is S = {n}.
- **Graphs.** T − A is injective exactly when the graphs of T and A in F^(n+m) meet only in 0, and T⁻¹(N) ∩ W is the intersection of the graph of T with W ⊕ N. For m = n the shifted observable is the complement relation of R34, restricted to the q^(mn) subspaces that are graphs. There it is invariant under translation, which is why characters diagonalize it. Intersections with products W ⊕ N do not identify ν; intersections with graphs do.
- **Inside a linear family.** Shifting the seed θ by a shifts the member T\_θ by T\_a. If θ ↦ T\_θ restricted to W is a bijection onto all linear maps from W to the output space, the probabilities Pr\[T\_(θ−a) injective on W\] determine the law of the seed. If a nonzero seed kills W they never do. Between these cases the answer depends on W: for Krylov sketches with q = 2, n = 6 and k = 3 it holds for 576 of the 1,332 three-dimensional W that no nonzero seed kills.

Test E40 confirms each statement by enumeration: the counterexample, the rank of the family in 19 cases, the transform at all 20,637 matrices of 19 cases, the exact recovery of 82 distributions, and 12,330 rank events. The transform f̂ itself is classical. It is an eigenvalue of the association scheme of bilinear forms (Delsarte 1978), and for m = n it gives the spectrum of the unitary Cayley graph of the matrix ring (Chen and Huang 2022).

## One orbit of test subspaces for Krylov kernels

For irreducible χ the kernels of Krylov sketches form one multiplicative orbit, and the preservation probabilities on one orbit of test subspaces form a cyclic system. It determines the kernel law exactly when a gcd condition holds. The condition holds in most cases computed, but not in all (R39).

**R39, the orbit system.** The construction and the criterion are Kareem Ibrahem's. Identify the space with F = F\_q\[t\]/(χ), where χ is irreducible of degree n and α is the class of t. Let U₀ = span(1, …, α^(k−1)) and K₀ = span(1, …, α^(n−k−1)) for 1 ≤ k ≤ n − 1. Let G be the group of nonzero elements of F modulo those of F\_q, cyclic of order L = (q^n − 1)/(q − 1).

- **Kernels.** The Krylov sketch of every nonzero seed has its kernel in the orbit of K₀ under G. The orbit has L members, and each is the kernel of q − 1 seeds.
- **System.** With f(g) = \[U₀ ∩ gK₀ = 0\] and ν(h) = Pr\[kernel = hK₀\], the probabilities on the orbit of U₀ are p(gU₀) = Σ\_h ν(h) f(g⁻¹h), a cyclic convolution.
- **Criterion.** For a generator g of G and F(X) = Σ\_j f(g^j) X^j, the system is invertible over the rationals exactly when gcd(F(X), X^L − 1) = 1.

When the criterion holds, L probabilities do the work of the \[n, k\]\_q probabilities of R34. The rest is added here.

- **Exact test.** The gcd is the product of the cyclotomic polynomials Φ\_d, d | L, that divide F. So the criterion takes one exact division per divisor of L, and the rank of the system is L minus the degree of the gcd.
- **Size and spectrum.** F(1) = q^(n−1) for every k. At a character ψ ≠ 1 of G the transform of f is q·A\_(k−1)·conj(A\_(n−k−1)) − A\_k·conj(A\_(n−k)), where A\_j is the sum of ψ over the monic polynomials of degree below j, evaluated at α.
- **Always invertible for k = 1 and k = n − 1.** There |F(ζ)|² = q^(n−2) at every L-th root of unity ζ ≠ 1, because the points outside a hyperplane form a difference set.
- **Not always invertible.** For (q, n, k) = (3, 4, 2) the criterion fails for 6 of the 18 irreducible polynomials, for example χ = t⁴ + 2t + 2. There Φ₂₀ divides F, the rank is 32 of 40, and two different kernel laws give the same 40 probabilities. It fails also for some χ with (q, n, k) = (7, 4, 2), again at Φ₂₀. It holds in the other 1,268 systems computed.
- **Several orbits.** For base subspaces U₁, …, U\_s of any dimensions up to k, the orbit probabilities determine the kernel law exactly when gcd(F₁, …, F\_s, X^L − 1) = 1. All k-subspaces together always satisfy this, by R34. For χ = t⁴ + 2t + 2 over F₃ no single orbit of planes is invertible. The orbit of the line F\_q fails only at Φ₂ and Φ₈, and together with the orbit of U₀ it has rank 40.

Test E41 checks the setup in 61 cases and the criterion in 1,280 systems over 18 pairs (q, n), in exact arithmetic except for the character-sum formula.

## Combining the results: repairs and open questions

Six combinations of R1 to R39 say more together than each result says alone. The table names the row of the obstruction table or the open question that each bears on. The first proves the component rule. The second and third answer two open questions in part: when every seed can fail, and how many seeds a recovering stack of Krylov sketches needs. The last three narrow the orbit criterion of R39, the windows of one sequence and the seed shifts of R38. R43 and R44 build on the orbit construction of Kareem Ibrahem (R39), and R45 on his shifted observable (R38).

| Combination | Bears on | Outcome |
| --- | --- | --- |
| R7 (factorization) with an irreducibility argument and the point count of R14 | Open question 1 | The component rule is proved (R40) |
| R12 (f\_W is a nonzero form of degree k) with the values of forms on F\_q^n, then R40 | Obstruction 1, open question 2 | Every seed can fail only for k ≥ q + 1; complete list over F₂ for n ≤ 8; no case over F₃ or F₅ for n ≤ 8 (R41) |
| R13 (invariant factors) with the stacks of R26 and R36 and a transfer step | Obstruction 3, open question 9 | The least number of seeds on the whole space, over every field; the Hall bound on subspaces (R42) |
| R39 with the duality R9, through a Gauss sum | Obstruction 18, open question 8 | The criterion reads A\_k² ≠ A\_(k−1)A\_(k+1); what the failing cases are; when a second orbit repairs them (R43) |
| R39 and R43 with the counting bound of A30(iii) | Obstruction 4, open question 5 | A bound for the failing windows in a coset (R44) |
| R38 with the kill law R1 and Möbius inversion R2 | Open question 11 | The transform of the set of good seeds as a restricted Möbius sum (R45) |

**R40, the component rule.** Let Z be nonderogatory over F\_q, and let W have dimension k and not be invariant under Z. The failure hypersurface {f\_W = 0} has exactly 1 + e absolutely irreducible components defined over F\_q, where e is the number of eigenvalues of Z in F\_q whose eigenvector lies in W. Hence

```math
\Pr[\text{fail on }W]=\frac{1+e}{q}+O\bigl(q^{-3/2}\bigr),\qquad
\Bigl|\#\{\text{failing seeds}\}-(1+e)\,q^{\,n-1}\Bigr|\ \le\ (k-1)(k-2)\,q^{\,n-3/2}+C_k\,q^{\,n-2},
```

with a constant C\_k that depends only on k. For the irreducible component the error term is at most (k − 1)(k − 2)·q^(n − 3/2) + 5k^(13/3)·q^(n − 2), by Theorem 5.2 of Cafure and Matera (2006), which has no condition on q.

- **The components.** In the algebra R = F\_q\[t\]/(χ) a seed h fails exactly when hc has degree below n − k for a nonzero c in the image C of W (R7). The seeds that fail through a c with deg gcd(c, χ) ≤ n − k form one component M. Over the algebraic closure they are the image of a vector bundle over an open set of the projective space of W, so M is absolutely irreducible. The other c contribute only the hyperplanes h(a) = 0 of the eigenvalues a whose eigenvector lies in W.
- **Where invariance enters.** If W is invariant only the hyperplanes occur, one for each eigenvalue of Z on W, and R33 gives the exact value. If W is not invariant, some unit seed fails over the algebraic closure, and this makes M a component different from every hyperplane.
- **Small fields.** On the F₂ instance of total failure the three components are h(0) = 0, h(1) = 0 and M = {h(0) = h(1)}: the three hyperplanes of one pencil, which cover F₂^n.
- **Checks.** For k = 2 the rule agrees with the table of R14. In the 135 cases of E42 with k = 2 and 3, the hyperplane of an eigenvalue fails entirely exactly when its eigenvector lies in W, and |q·Pr\[fail\] − (1 + e)| is at most 3/q.
- **Sharpened by R93.** The error is at most k⁴/q², by a count that uses no estimate of Lang–Weil type. R93 also gives the degree of M and the factor of f\_W that defines it.

**R41, when every seed can fail.** Let Z be nonderogatory over F\_q and let W have dimension k.

- **Threshold.** If k ≤ q, some seed in F\_q^n is injective on W, and at most k q^(n−1) − (k − 1) q^(n−2) seeds fail. A nonzero form of degree at most q has a nonzero value on F\_q^n, and f\_W is such a form (R12). The count is Serre's bound. It gives Pr\[fail\] ≤ k/q − (k − 1)/q², against k/q in R14, and it is attained for k = 2 and, in 22 of the pairs (χ, k) computed, for k = 3.
- **At the threshold.** For k = q + 1 every seed fails exactly when f\_W is a combination of the forms x\_i^q x\_j − x\_i x\_j^q.
- **Range for q ≥ 3.** Every seed can fail only when q + 1 ≤ k ≤ n − 2, so n ≥ q + 3. The earlier searches for q = 3, n ≤ 5 and q = 5, n ≤ 4 lay outside this range and could not have found a case.
- **F₂.** If t²(t + 1)² divides χ, every seed fails on W = g·span(1, t(t + 1)², t²(t + 1)) with g = χ/(t²(t + 1)²) and k = 3, where f\_W = h(0)·h(1)·(h(0) + h(1)), and on the span of the units {c : c(0) = c(1)} with k = n − 1. For n ≤ 8 the exact search finds total failure for no other χ, and 1, 4, 20, 64 and 239 failing subspaces for n = 4 to 8.
- **Exact search.** Every seed fails on W exactly when the Plücker vector of W lies in the kernel of the matrix of the k × k minors of O\_k(Z, s), evaluated at every seed. Over F₃ no such subspace exists for n ≤ 8, nor for n = 9 with k = 4 or 5; over F₅ none exists for n ≤ 8. For a few χ, such as t³(t + 1)³ with k = 4, the minors are dependent as functions on F₃^n, but no dependency is a Plücker vector.
- **No pencil for q ≥ 3.** Over F₂ the form f\_W of the instance is a product of the three hyperplanes of a pencil. By R40 at most three components of the hypersurface lie in one pencil, so for q ≥ 3 and k = q + 1 a failing f\_W could not be such a product of q + 1 hyperplanes.

**R42, chain bases and the least number of seeds.** Let Z be any n × n matrix over any field, with invariant factors of degrees d\_1 ≥ … ≥ d\_t. There are seeds s\_1, …, s\_d for which the sketches O\_(k\_i)(Z, s\_i) stack to an invertible n × n matrix exactly when (k\_1, …, k\_d), in decreasing order, is majorized by (d\_1, …, d\_t):

```math
k_1+\dots+k_j\ \le\ d_1+\dots+d_j\quad\text{for every }j,\qquad k_1+\dots+k_d=n .
```

- **Least number of seeds.** For sketches with k rows on the whole space, d\* = max(t, ⌈n/k⌉). With a price a per seed and b per row, C\* = a·max(t, ⌈n/k⌉) + b·n. R36 had the case k = n.
- **Construction.** One transfer step moves the last vector of a long chain to a shorter chain. It needs only that c or c + 1 is nonzero, so it works over F₂. In E42, 1,827 steps build all 1,281 stacks whose type is majorized, for the 313 similarity classes over F₂ with n ≤ 5 and over F₃ with n ≤ 4. Exhaustive search finds no stack for the 252 types that are not majorized.
- **Classical core.** The statement is the module form of Rosenbrock's theorem on controllability indices and invariant factors (Rosenbrock 1970; Zaballa 1987 treats a related completion problem over arbitrary fields). The proof in the [Proofs tab](proofs.md) is self-contained.
- **Obstruction repaired.** For Z = C\_p ⊕ C\_p no single seed is injective in dimension 3. Two seeds with two rows each are invertible on the whole space, because the type (2, 2) is majorized by (2, 2).
- **Subspaces.** For a stack of d sketches with k rows the Hall bound of R24 is h\_d(W) = min over U ≤ W of dim W − dim U + d·min(k, deg μ\_U), with μ\_U the minimal polynomial of Z on the invariant hull of U. The least d with h\_d(W) = dim W is the largest value of ⌈dim U / min(k, deg μ\_U)⌉, the price bound of R36. The bound is attained for nonderogatory Z when dk ≥ n or dk ≤ q, and for every W when Z is diagonalizable over the field. For other Z it is not proved; it was reached in all 22,380 cases of E42.
- **Nonderogatory Z.** Hence ⌈dim W / k⌉ ≤ d\*(W) ≤ ⌈n/k⌉, with equality on the left when k·⌈dim W / k⌉ ≤ q. Total failure (R41) is the case in which the left value is missed.

**R43, the orbit criterion through duality.** Let χ be irreducible, ψ ≠ 1 a character of G, and A\_j the sums of R39, with A\_0 = 0 and A\_1 = 1. Then

```math
A_j=q^{\,j-n+1}\,A_{n-1}\,\overline{A_{n-j}}\quad(0\le j\le n),\qquad
\widehat f(\psi)=\frac{q^{\,n-k-1}}{A_{n-1}}\bigl(A_{k-1}A_{k+1}-A_k^{2}\bigr).
```

- **The criterion.** The criterion of R39 fails at ψ exactly when A\_k² = A\_(k−1)A\_(k+1). It fails at the same characters for k and for n − k.
- **Source.** The first identity is the duality R9 in Fourier form. For every subspace C of dimension k, a Gauss sum gives |A\_C| = q^(k−n/2)·|A\_(C^⊥)|.
- **The failing cases.** For n = 4 and k = 2 the criterion fails at ψ exactly when |A\_2(ψ)|² = q, that is when the two inverse roots of 1 + A\_2 T + A\_3 T² differ by a primitive cube root of unity. Of the q orbits of planes that are not multiples of the subfield F\_(q²), 1 fails for q = 3, 2 for q = 7, 6 for q = 17 and 10 for q = 23, and none for q = 2, 5, 11, 13 and 19. The failing characters have order 20 for q = 3 and 7, order 15 for q = 17, and both orders for q = 23. So Φ₂₀ is one of two cases seen so far.
- **A second orbit.** The orbit of g·span(1, …, α^(j−1)) with j ≤ k has the factor A\_(j−1)A\_(k+1) − A\_j A\_k in place of the bracket. The orbit of the line alone determines the kernel law exactly when no A\_k(ψ) is zero. The orbits of the line and of span(1, α) together do so exactly when no ψ has A\_k = A\_(k+1) = 0. This cannot happen for k = 1 or k ≥ n − 2, hence not for n ≤ 4, and no such ψ occurs in the 356 systems of E42.
- **Use.** For irreducible χ the kernel of the sketch names the seed up to a scalar. So the 2L preservation probabilities of two orbits identify the law of a non-uniform seed up to scalars.

**R44, windows of one sequence.** Let χ be irreducible, H the subgroup of G generated by α, and I its index. For a subspace with image C of dimension k and a seed h, the window at shift m fails exactly when hα^m lies in the set Q of the quotients v/c of a point of V by a point of C. So every window fails exactly when the coset hH lies in Q, and in every case

```math
\#\{\text{failing windows in one period}\}\ \le\ \frac{1}{I}\Bigl(\binom{k}{1}_{\!q}\binom{n-k}{1}_{\!q}+(I-1)\,m_k\,m_{n-k}\Bigr),\qquad
m_j=\min\Bigl(\binom{j}{1}_{\!q},\ q^{\,j-n/2}\binom{n-j}{1}_{\!q}\Bigr).
```

- **Against counting.** Without the second term this is the counting bound behind A30(iii). The two agree for k = n/2, and the new one is smaller otherwise. For q = 3, n = 6 and k = 2 it excludes a whole failing coset up to index 5, and counting only for index 2. At index 4 at most 46 of the 91 windows of a period fail, over all 11,011 planes.
- **Sharpness.** The bound is attained for k = 1 with q = 3 and n = 4, at the indices 2 and 5. Whole cosets do fail where it allows them: 42 and 504 pairs (C, coset) for χ = t⁶ + t³ + 1 with k = 2 and 3, the polynomial of the obstruction table.

**R45, seed shifts in a family.** For a linear family and a subspace V, let E(V) be the span of the functionals θ ↦ y(T\_θ v) with v in V; its dimension is ρ(V). The set G\_W of the seeds that are injective on W has the transform

```math
\widehat{G_W}(c)=|\Theta|\sum_{V\le W,\ c\in E(V)}(-1)^{\dim V}\,q^{\binom{\dim V}{2}-\rho(V)} ,
```

and the shifted seed probabilities of R38 determine the seed law exactly when this is nonzero for every c.

- **The two settled cases.** At c = 0 the sum is the number of good seeds. For c outside E(W) the sum is empty; this is the case of a nonzero seed that kills W.
- **Lowest term.** If, for every c, the signs of the terms with the least exponent do not add up to a multiple of the characteristic, the law is determined. In the eight Krylov families of E42 this test is exact: it certifies the 686 determined subspaces of 2,574 and no other. For q = 2, n = 6 and k = 3 it reads: W has evaluation rank 6 and an odd number of planes of evaluation rank 6. That holds for the 576 determined subspaces.

**What stays open.** The worst rank profile (question 3) concerns several subspaces at once, and R41 bounds one. The two-seed law (4), the signs for four or more rows (6), invariants beyond the cut ranks (7) and the stability constant (10) are not touched by these combinations. In the questions that were narrowed, four things remain: whether every seed can fail for some q ≥ 3; whether Krylov stacks attain the Hall bound for every Z; which fields and character orders make the orbit criterion fail; and whether the lowest-term test for seed shifts is always exact.

Test E42 checks every statement of R40 to R45 on small cases. The script X42 holds the long searches, which run separately.

## Failing shifts without Hypothesis S: identity tests and zero detection

Statements about the failing shifts E(W) of an integer window sequence are of two kinds. An identity test asks whether the sequence Δ\_W, or a product of such sequences, is zero at every shift, or at every shift of a class; finitely many terms decide it. Zero detection asks whether a sequence that is not identically zero has a zero, and where; in general that is the Skolem problem (A32(c)). Kareem Ibrahem proposed five statements that separate the two. All five hold, the second and the fourth in a sharper form. Whether some window preserves several subspaces at once needs no hypothesis. Hypothesis S is needed only for the bound θ on the isolated failing shifts.

| Question | Kind | Hypothesis S | Result |
| --- | --- | --- | --- |
| Does some window preserve every W\_j? | Identity test | Not needed | R46: decided by the first H windows |
| Which whole classes of shifts fail? | Identity test | Not needed | R48: classes modulo a computable L |
| Can a whole class fail for this Z at all? | Identity test | Not needed | R49: not if χ is primitive modulo one prime above the bound G |
| How many shifts fail outside whole classes? | Count | Not needed | Finitely many (A31(i)); a p-adic count for each instance (R50) |
| Which shifts are they? | Zero detection | Needed in general (A32(c)) | Settled without it when one product dominates, when residues exclude a zero, or when the p-adic count is met (R50) |

**Notation.** Δ\_W(m) = ω\_s·A^m·ω\_W, where A is the k-th compound of Z, of size N, and ω\_s and ω\_W are the Plücker vectors of the sketch and of W (A29(i), R28). The eigenvalues of A are the products ξ\_I of k eigenvalues of Z. For subspaces W\_1, …, W\_t of dimensions k\_1, …, k\_t let P(m) be the product of the Δ\_(W\_j)(m). A weight is an integer vector c that is a sum of indicator vectors of sets of sizes k\_1, …, k\_t. H is the number of weights, and λ^c is the product of the λ\_i^(c\_i) over the eigenvalues λ\_i of Z.

**R46, identity tests (proposed by Kareem Ibrahem).** For every Z over every field, P is again a sequence u·B^m·v, with B the Kronecker product of the compounds. By Cayley–Hamilton it satisfies a linear recurrence of order N\_1⋯N\_t, and by R47 one of order H.

- **Simultaneous preservation.** Some window preserves every W\_j exactly when P(m) ≠ 0 for some m below H. If Z is invertible, every run of H consecutive windows then contains one. This holds over every field and uses no hypothesis.
- **Zero divisors.** The test has to be made on P. For Z = diag(1, −1) and s = (1, 1), the line W₁ spanned by (1, 1) fails exactly at the odd shifts and the line W₂ spanned by (1, −1) exactly at the even ones. Each is preserved by every second window, and no window preserves both.
- **Covering.** In characteristic zero no window from the shift n on preserves every W\_j exactly when the whole failing classes of the single W\_j (R48) cover every residue; for invertible Z no window at all does then. Otherwise all but finitely many windows of some class preserve all of them, so the preserving windows have density at least 1/L.
- **No hypothesis.** The test for emptiness needs none. Listing all the preserving windows needs the bound θ of R35, which is conditional.
- **The range is attained.** For one plane in dimension 4 the shifts below N = 6 are all needed in general: by R95 a plane whose first preserving window has the shift 5 exists exactly when the coefficient of t³ or of t in χ is zero.
- **Checks.** The recurrence holds in 10 integer instances for the Kronecker product and in 15 for the weight polynomial. For x⁴ − 2, four lines that fail on the four classes modulo 4 give a product that vanishes at all 201 shifts computed; without any one of them, the windows of its class preserve the other three. In 240 random families for four degenerate matrices the product vanishes identically exactly when the classes cover, which happens 22 times. Over F₃, F₅ and F₇, in 243 families the longest run of simultaneous failure stays below the order of P, and in 27 more no window preserves all.

**R47, the order of the product (bound proposed by Kareem Ibrahem).** Let every W\_j have dimension k. The functional ω\_s ⊗ … ⊗ ω\_s is symmetric, so P factors through the t-th symmetric power of F^N and has order at most C(N + t − 1, t). This is the proposed bound. It is not sharp: the products of t of the ξ\_I repeat whenever the index sets have the same weight, and

```math
\operatorname{ord} P\ \le\ H(n,k,t)=\#\Bigl\{c\in\{0,\dots,t\}^n:\ \sum_i c_i=kt\Bigr\}\ \le\ \prod_{i\le k,\ j\le n-k}\frac{t+i+j-1}{i+j-1}\ \le\ \binom{N+t-1}{t}\ \le\ N^t .
```

- **Every Z.** The weight polynomial Ψ(x), the product of x − λ^c over the weights c, annihilates the Kronecker product of the compounds for every Z, diagonalizable or not. Its coefficients are integer polynomials in the coefficients of χ. So P satisfies a recurrence of order H for every Z, seed and family of subspaces.
- **Mixed dimensions.** The weights are the nonnegative integer vectors majorized by the partition conjugate to (k\_1, …, k\_t), by the Gale–Ryser theorem. For equal dimensions these are the integer points of the t-th dilate of the hypersimplex.
- **Sharp.** For random Z, seed and subspaces over a large prime field the order is exactly H in all 36 cases: 19 against 21 and 36 for two planes in dimension 4, 44 against 56 and 216 for three, and 141 against 210 and 400 for two subspaces of dimension 3 in dimension 6.
- **The middle bound.** The functional also vanishes on the Plücker relations, so P lives in the degree-t part of the coordinate ring of the Grassmannian. Its dimension is the number of plane partitions in a box with sides k, n − k and t (Hodge 1943). The t-th powers of Plücker vectors span exactly this dimension in the six cases tested.
- **Repeated products.** For diagonalizable Z the order is at most the number of distinct values λ^c, so multiplicative relations among the eigenvalues lower it. For two planes in dimension 4 the order is 13 for reciprocal pairs (g, 1/g, h, 1/h), 9 for a geometric progression and 8 for sign pairs (g, −g, h, −h), against H = 19. For subspaces in special position it is the number of distinct λ^c over the sums of one basis from each support (R50).
- **Checks.** Test E43 confirms the chain of inequalities in 24 cases, the description of the weights by majorization in 8 mixed cases, and Ψ on 15 Jordan types, 13 of them not diagonalizable and two singular. The order equals the number of distinct values in 24 cases with relations and in 12 with special supports.

**R48, the period (proposed by Kareem Ibrahem).** Let the field have characteristic zero, and let L be the least common multiple of the orders of the roots of unity among the quotients ξ\_I/ξ\_J of nonzero products. Then

```math
E(W)\cap[n,\infty)\ =\ \{\,m\ge n:\ m \bmod L\in R\,\}\ \cup\ \text{a finite set},\qquad R=\{\,a:\ \Delta_W(a+Lj)=0\ \text{for}\ N\ \text{consecutive}\ j\,\}.
```

So L takes the place of ψ, and the whole failing classes are found by identity tests. No hypothesis is used.

- **One modulus for every k.** For rational Z, L divides the number w of roots of unity in the splitting field K of χ. The same w serves every k and every product of window sequences. φ(w) divides the degree of K, which divides n!.
- **Frobenius bound.** Let χ have integer coefficients, let p be an odd prime that does not divide the discriminant of its squarefree part, and f the least common multiple of the degrees of the irreducible factors of χ modulo p. Then w divides p^f − 1. The greatest common divisor G over a few primes is a computable multiple of w.
- **A period that depends on N alone.** For an integer recurrence of order N, L divides ψ\*(N), the least common multiple of the r with φ(r) ≤ N(N − 1): ψ\*(2) = 12, ψ\*(3) = 2520 and ψ\*(4) = 720720. So the function ψ of Hypothesis S exists without any hypothesis, and only θ is hypothetical. R85 sharpens the period: it is bounded in terms of the size n of Z alone, and its least value is known for the orders up to 6.
- **Which W fail on a whole class.** Group the products into classes whose quotients are roots of unity. For Z with distinct eigenvalues, W fails on the class a exactly when the sum of c\_I ξ\_I^a over each class of products is zero, where the coefficients c\_I of R50 are linear in the Plücker coordinates of W. These W form a linear section of the Grassmannian, cut by at most as many linear forms as there are classes. In characteristic zero this describes the pairs (W, s) of open question 5.
- **Classical core.** The finite remainder is the Skolem–Mahler–Lech theorem (Lech 1953). That the whole classes can be computed is a theorem of Berstel and Mignotte (1976).
- **Checks.** L computed exactly, by counting the distinct r-th powers of the products, agrees with floating-point eigenvalues for thirteen matrices, with L = 1, 2, 3, 4, 5 and 9, and it divides G in every case. All 156 recurrences x² + ax + b with |a|, |b| ≤ 6 have L in {1, 2, 3, 4, 6}. For 1,200 random pairs (s, W) every class that passes the identity test fails at all shifts up to 420. 52 pairs have such a class, and 50 failing shifts lie outside these classes, the last at shift 27. From the linear equations, 46 subspaces were built that fail on a chosen class.

**R49, one prime without Hypothesis S (combination proposed by Kareem Ibrahem).** Let χ be primitive modulo p, and F = (p^k − 1)(p^(n−k) − 1)/(p − 1).

- **Frobenius conjugacy.** Modulo a prime of K above p the roots of χ are γ, γ^p, …, γ^(p^(n−1)), with γ of order p^n − 1. So ξ\_I reduces to γ^e(I), where e(I) is the sum of the p^i with i in I. The e(I) are distinct modulo p^n − 1, and two of them differ by at most F.
- **Orders.** Hence the N products are distinct, and a root of unity ξ\_I/ξ\_J with I ≠ J has order at least (p^n − 1)/F, which exceeds p − 1.
- **Criterion.** Let G be a multiple of w, for instance the Frobenius bound of R48. If G is below (p^n − 1)/F, in particular if p > G, no quotient of two different products is a root of unity. Then L = 1, and E(W) is finite for every nonzero seed and every W of dimension k (A31(ii)). R35 had this for p > ψ under Hypothesis S.
- **The proposed route.** A whole failing class is a progression of modulus L, and by R35 a progression of failing shifts has modulus at least (p^n − 1)/F. This gives the same criterion for seeds that are not zero modulo p. The argument through the orders removes that condition and explains the threshold.
- **Sharp.** x² + x + 1 is primitive modulo 2, x² − 2x + 2 modulo 3 and x² − 3x + 3 modulo 5. The quotients of their roots have the orders 3, 4 and 6, each equal to (p^n − 1)/F.
- **Checks.** The reduction is verified in the fields with p^n elements for 21 triples (p, n, k). Over integer polynomials of degree 2, 3 and 4 in small boxes, in 780 triples (χ, p, k) with χ primitive modulo p no quotient is a root of unity of order below (p^n − 1)/F. Ten triples have L > 1, all at or above the threshold. The criterion holds in 750 triples, and in each of them L = 1 and the products are distinct.

**R50, certificates for one instance.** Frobenius conjugacy, Schur functions and multiplicative relations each give a certificate. Two classical methods of zero detection are added, because they settle many instances.

- **Coefficients.** Let Z have distinct eigenvalues λ\_i with eigenvectors v\_i, let σ\_i be the coordinates of the seed in the dual basis, and Ω\_I the Plücker coordinates of W in the eigenbasis. Then Δ\_W(m) is the sum of c\_I ξ\_I^m over the k-subsets I, with c\_I = V(λ\_I)·σ\_I·Ω\_I, where V is the Vandermonde product and σ\_I the product of the σ\_i with i in I. For a cyclic seed the support, the set of I with c\_I ≠ 0, is the set of bases of the matroid of W in the eigenbasis. The order of Δ\_W is the number of distinct products with nonzero total coefficient.
- **Schur functions.** Let Z be the companion matrix of χ with the first unit vector as seed, and T the change of basis from the powers of t to the complete symmetric functions of the roots. For W spanned by the columns J of T^(−1), Δ\_W(m) is the Schur function s\_μ(λ\_1, …, λ\_n) with μ = ν(J) + ((m − n + k)^k): a fixed shape plus a rectangle that grows with the shift. The coefficient of ξ\_I^m is s\_ν(λ\_I) divided by the product of the λ\_i − λ\_j with i in I and j outside I. So the support of such a W is read off from Schur functions of k of the eigenvalues.
- **A dominant product gives the last failing shift.** If one nonzero product in the support exceeds every other in absolute value, usual or p-adic, then Δ\_W(m) ≠ 0 from an explicit shift m₀ on, and E(W) is found by checking the shifts below m₀. If Z is invertible and its eigenvalues have pairwise distinct absolute values, this holds for every W and every cyclic seed: the dominant product is the greedy basis of the matroid (Gale 1968). For such Z, A32(a) and (b) hold without Hypothesis S, with m₀ in the place of θ.
- **Residues.** If Δ\_W(m) is nonzero modulo p throughout one period of Z modulo p, no window fails.
- **A p-adic count.** Let p be an odd prime that does not divide det Z, and M the order of Z modulo p. Strassmann's theorem bounds the number of failing shifts in each class modulo M, negative shifts included, by a number computed from finitely many terms. When the bound is met in every class, the list of failing shifts is complete.
- **Roots of unity.** For invertible Z, no quotient of two products is a root of unity exactly when the characteristic polynomial of the G-th power of the compound is squarefree. One prime modulo which it is squarefree proves it.
- **Limits.** For k = 1 every integer recurrence is a window sequence (A32(c)), so no certificate covers every instance unless the Skolem problem is decidable. At a prime that does not divide det Z every product is a p-adic unit, so a p-adic dominant product needs a prime that divides det Z.
- **Checks.** The coefficient formula is exact in 157 integer instances and the Schur identities in 195 pairs (matrix, J). With eigenvalues of distinct absolute values and planted failing windows, all failing shifts lie below m₀ in 426 integer instances and in 166 symmetric matrices with irrational eigenvalues. Of 136 random instances with no failing shift up to 600, a prime p ≤ 23 proves for 98 that none exists. The p-adic count proves that Berstel's sequence has exactly the six zeros 0, 1, 4, 6, 13 and 52, and that the list of failing shifts is complete in 50 of 72 instances with planted failures.

**Outside the Krylov family.** Let S be any k × n matrix and M any n × n matrix, and take the windows S·M^m. Then det(S·M^m·B\_W) = ω\_S·A^m·ω\_W with A the k-th compound of M, the same form as before.

- **What carries over.** R46, R47 and R48 hold word for word, also with a different sketch for every subspace: the product rule, the identity tests, the order H, the period L, which depends on M alone, and the linear section.
- **Coefficients.** For M with distinct eigenvalues, c\_I = Ω\_I(S)·Ω\_I(W), the product of the Plücker coordinates of the row space of S and of W in the eigenbasis. The support is the set of common bases of two matroids. A Krylov sketch with a cyclic seed is the case in which the first matroid is uniform.
- **What needs the Krylov form.** The guarantee that some window preserves W (A29(ii)), with it the finiteness in R49, and the dominant product of R50. For M = diag(8, 4, 2, 1), the sketch S with the rows (1, 1, 0, 0) and (0, 0, 1, 1) and W spanned by (1, 0, 1, 0) and (0, 1, 0, 1), the common bases are {1, 4} and {2, 3}. Their products 8·1 and 4·2 are equal and their coefficients are 1 and −1, so no window preserves W, although the eigenvalues have distinct absolute values. When the products are distinct, as under the criterion of R49, an arbitrary sketch either shares no basis with W, and then no window preserves W, or fails at finitely many shifts.
- **Checks.** The form holds in 12 integer instances, and the recurrence of order H in 9 with a different sketch for every subspace; over a large prime field the order is exactly H in 7 cases. The coefficient formula is exact in 77 integer instances with between 0 and 10 common bases; in the 9 without a common basis no window preserves W. For the instance above the determinant vanishes at all 61 shifts computed, and Lean proves it for every shift; 50 Krylov sketches of the same M with cyclic seeds preserve W from the shift 2 on. For 554 pairs of small sketches and subspaces over two degenerate matrices, 23 sequences vanish from the shift n on, the 261 classes that pass the identity test in the others fail entirely, and no shift outside these classes fails.

**Where Hypothesis S enters.** The decomposition of E(W) into whole classes and a finite remainder, the period, the test for simultaneous preservation and the exclusion of periodic failure by one prime do not use Hypothesis S. The hypothesis is used for θ: for the list of the isolated failing shifts, for the certificate that every window is injective, and for the bound of A32(b), except in the cases settled by R50. Test E43 checks every statement of R46 to R50.

## What R46 to R50 add to the combinations

R46 to R50 bring one tool that the earlier results lacked: the expansion of the seed form f\_W in eigen-coordinates (R50), whose exponents are controlled by Frobenius conjugacy (R49) and whose equal products can be grouped (R48). Three combinations follow. They narrow open questions 2 and 5, explain five rows of the obstruction table by two mechanisms, bound a sixth from the other side, and carry the certificates of R50 over to stacks. Nine open questions are not touched.

| Combination | Bears on | Outcome |
| --- | --- | --- |
| R50 and the conjugacy of R49, with A4 and the value principle of R41 | Obstructions 1, 2 and 13; open question 2 | The minors are independent as functions unless k ≥ q + 1 and ov(χ) ≥ 2; no total failure for squarefree χ; q − 1 subspaces always share a seed (R51) |
| R48 and R50, with the field model of R39 | Obstructions 4, 5 and 20; open question 5 | W fails at every window exactly when the coefficients cancel inside every class of equal products; the failing cosets in terms of W (R52) |
| R50 with the stacks of R26 and R42 | Obstruction 20 | The identity tests and the dominant product hold for stacks with generic seeds (R53) |

**R51, when every seed can fail.** Let Z be nonderogatory over F\_q with χ = Π χ\_i^(m\_i) and deg χ\_i = d\_i. Let ov(χ) be the sum of d\_i·(m\_i − q + 1) over the factors with m\_i ≥ q: the number of Jordan coordinates in which a minor of the sketch can have degree q or more.

- **Carry principle.** In Jordan coordinates over the algebraic closure, every minor of O\_k(Z, s) has degree at most m\_i in the coordinates of χ\_i, and on F\_q^n the coordinates of conjugate roots are q-th powers of each other. So a combination of the minors that vanishes at every seed has an exponent of at least q in each of its monomials.
- **Generic implies counting.** If k ≤ q or ov(χ) ≤ 1, the minors are linearly independent as functions on F\_q^n. So A4 holds by counting, and every W of dimension k is preserved by some seed.
- **Total failure.** Every seed can fail on a subspace only if k ≥ q + 1 and ov(χ) ≥ 2. It never happens for a squarefree χ, over any finite field and for any k. For q = 3 it needs two linear factors of multiplicity 3, one of multiplicity 4, or an irreducible factor of higher degree with multiplicity 3.
- **Several subspaces.** If χ is squarefree, any q − 1 subspaces of any dimensions have a common good seed. In general it suffices that Σ\_j min(k\_j, m\_i) ≤ q − 1 for every i. With q subspaces it can fail.
- **A set of seeds for all families.** For primitive χ and t ≤ q − 1 subspaces, every run of H consecutive seeds α^m contains a common good seed, with H the number of weights of R47.
- **Irreducible χ.** f\_W(s) = Σ\_I C\_I y^(e(I)), with y = Σ s\_j α^j and e(I) the sum of the q^l over l in I. A family fails at every seed exactly when the products of the coefficients cancel inside every class of exponents modulo q^n − 1. This is the mechanism of the second row of the obstruction table.
- **Checks.** In all 6,170 pairs (χ, k) over F₂ (n ≤ 7), F₃ (n ≤ 5, and n = 6 with k = 4 and 5) and F₅ (n ≤ 4), dependent minors occur only where k ≥ q + 1 and ov(χ) ≥ 2: in 98 of 260 such pairs over F₂ and in 3 of 75 over F₃. The three over F₃ belong to the three products of two cubes of linear factors, with n = 6. Total failure occurs on 5 of 30,816 subspaces (F₂ with n ≤ 5, F₃ with n ≤ 4), all with t²(t + 1)² dividing χ. For squarefree χ every pair of subspaces has a common good seed over F₃ (1,190,880 pairs, n = 3 and 4) and over F₅ (189,100 pairs, n = 3); over F₂ 5,685 of 1,121,100 pairs have none, and over F₃ 94 of 46,800 triples. The formula for irreducible χ is exact on 326 subspaces, and the class criterion on 8,080 pairs over F₂. For primitive χ over F₃ the longest run without a common good seed is below H in all 44,215 pairs, and it reaches H − 1.

**R52, class sums.** Let Z be invertible with distinct eigenvalues, and let the window sequence be Σ\_I c\_I ξ\_I^m, for a Krylov sketch (R50) or for any sketch moved by Z.

- **Criterion.** W fails at every window exactly when, for every value v, the coefficients c\_I of the products ξ\_I = v add up to zero. For a fixed sketch these are linear equations in the Plücker coordinates of W. With distinct products they have no solution for a Krylov sketch with a cyclic seed, which is A29(ii).
- **Three rows of the obstruction table.** In A29(iv) the classes of the products 2 and −2 hold the coefficients 1, −1 and −3, 3. In the instance outside the Krylov family the class of 8 holds 1 and −1. For χ = t⁶ + t³ + 1 over F₂ the 15 products of two conjugates fall into 9 classes.
- **Cosets over F\_q.** For irreducible χ the products are α^(e(I)), so the classes are the residues of e(I) modulo the period of α. The coset of the seed h fails entirely exactly when the sum of C\_I h^(e(I)) over every class is zero. This describes the failing pairs of R44 in terms of W, which open question 5 asked for.
- **The example.** For χ = t⁶ + t³ + 1 and k = 2, six classes have one member, and their equations say that W is a line over F₄, the field that contains α³. The planes that fail on some coset are exactly the 21 planes invariant under Z³, and each fails on 2 of the 7 cosets. These are the 42 pairs of R44.
- **Checks.** The criterion is exact for every k-subspace and every coset in 24 cases (χ, k) over F₂ and F₃. It gives 42 and 504 failing pairs for χ = t⁶ + t³ + 1 with k = 2 and 3, as in R44, 9 for a polynomial of period 21 with k = 3, 20 for the two quartics of period 16 over F₃, and none in the other cases.

**R53, stacks as one sketch.** A stack S of Krylov sketches with k\_1, …, k\_d rows and seeds s\_1, …, s\_d, moved by Z, is a sketch of the kind treated at the end of R50. For Z with distinct eigenvalues its Plücker coordinates in the eigenbasis are Ω\_I(S) = Σ ± Π\_j V(λ\_(I\_j))·σ^(j)\_(I\_j), the sum over the ordered partitions of I into sets of the sizes k\_1, …, k\_d.

- **Generic seeds.** Each Ω\_I(S) is a nonzero polynomial in the seeds, so for generic seeds none vanishes. Then every window sequence of the stack is supported on the bases of the matroid of W, as for a Krylov sketch with a cyclic seed.
- **Consequence.** R46 to R48 hold for stacks in any case. With generic seeds and eigenvalues of distinct absolute values, the greedy basis is the dominant product and the last failing shift is explicit, as in R50. So the last row of the obstruction table needs a sketch with a vanishing minor in the eigenbasis; being a Krylov sketch is not the point.
- **Checks.** The expansion is exact for 70 integer stacks of two or three seeds, and no minor vanishes in 66 of them. In these, with 134 planted failing windows, the greedy basis is the dominant product and every failing shift lies below the threshold; the largest threshold is 18 and the largest failing shift 8.

**What stays open.** R46 to R50 do not touch the second term of the component rule (question 1), the worst rank profile (3), the law for two seeds (4), the signs for four or more rows (6), invariants beyond the cut ranks (7), the orbit criterion (8), the Hall bound for every Z (9), the stability constant (10) and the lowest-term test (11). In question 2 it is still open whether every seed can fail for some q ≥ 3: R51 restricts χ, but does not exclude the polynomials with ov(χ) ≥ 2. In question 5 the equations of the failing pairs are explicit, but their solutions are computed case by case.

Test E44 checks every statement of R51 to R53; on its own it runs in 13 s.

## Additions of 13 December 2026: R55 to R68

Eight statements proposed by Kareem Ibrahem were checked (R55 to R62), and six statements follow when they are combined with the earlier results (R63 to R68). All fourteen are proved in the [Proofs tab](proofs.md) and tested by E47. A ninth proposal, that for q ≥ 3 every seed can fail only when k ≥ q + 2, is not proved; open question 2 says what is known.

**R55, the kernel law over Z/N on the full lattice.** Take the Krylov sketch over Z/N with a uniform seed, a submodule W, the kernel K\_s of O\_m(Z, s) on W, and D(U) = Σ\_(i\<m) Z^i U.

- Pr\[U ≤ K\_s\] = 1/|D(U)| for every submodule U of W.
- Pr\[K\_s = K\] = Σ μ(K, U)/|D(U)|, the sum over the submodules U of W that contain K, with μ the Möbius function of the lattice of submodules. μ(K, U) is 0 unless rad(N)·U ≤ K, and then it is the product over the primes p of N of (−1)^d p^(d(d−1)/2), where p^d is the order of the p-part of U/K. For K = 0 this is the socle law R5.
- For N = p^a the kernel has a type, K\_s ≅ ⊕ (Z/p^j)^(b\_j), and ℓ\_r = log\_p |K\_s\[p^r\]| = Σ\_j b\_j·min(j, r). So b\_r = 2ℓ\_r − ℓ\_(r−1) − ℓ\_(r+1), and the law of the type follows from the second item.
- The mean of |K\_s\[p^r\]| is the sum of 1/|D(Rw)| over the w in W\[p^r\]: a sum over elements, not over submodules.

The first three items are Kareem Ibrahem's; the fourth is added here. The Möbius function of a finite abelian group is Hall's ([Hall 1936](https://doi.org/10.1093/qmath/os-7.1.134), not read in full).

**R56, the evaluation rank as a q-polymatroid.** For a linear family over F\_q with dim(Y/N) = m put r(U) = ρ\_N(U)/m. Then 0 ≤ r(U) ≤ dim U, r(U) ≤ r(V) when U ≤ V, and r(U + V) + r(U ∩ V) ≤ r(U) + r(V). So r is the rank function of a q-polymatroid, represented by the matrix space C of the members read modulo N. For the dual matrix space, ρ of the dual at U equals m·dim U − ρ(X) + ρ(U⊥). r need not be an integer. The statement is Kareem Ibrahem's. It is the q-polymatroid that the literature attaches to a rank-metric code, with its duality ([Gorla et al. 2020](https://doi.org/10.1007/s10801-019-00889-4), not read in full; [Shiromoto 2019](https://doi.org/10.1007/s10623-018-0576-0), not read in full). So the kill law R1 and the kernel law R2 depend on a family only through this q-polymatroid.

**R57, two seed coordinates in F₈.** For s, t in F₈ and α outside F₂ let T be the 3 × 3 matrix over F₂ with columns s, αs, t. It is invertible exactly when s ≠ 0 and t is outside the span of s and αs: 28 of the 64 seeds. The additive transform of the indicator of the good seeds is 28 at (0, 0), −4 at (a, 0) with a ≠ 0, and 4 or −4 elsewhere, so it never vanishes. By R45 the shifted probabilities of a good seed determine the law of the seed. The example is Kareem Ibrahem's.

**R58, two independent seeds.** Let B = L\_s A R\_t with independent uniform seeds and both families linear. For a subspace U put J\_t = A R\_t U, and let ρ\_R(U, I) be the codimension of the t with J\_t ≤ I and ρ\_L(J, N) that of the s with L\_s J ≤ N. Then Pr\[J\_t ≤ I\] = q^(−ρ\_R(U, I)), Pr\[J\_t = J\] = Σ\_(I ≤ J) μ(I, J) q^(−ρ\_R(U, I)), and

Pr\[B U ≤ N\] = Σ\_J Pr\[J\_t = J\]·q^(−ρ\_L(J, N)).

With R2 this gives the law of the relative kernel of B, and with Möbius inversion on a product of lattices the joint law of several tests, the leading minors among them. The construction is Kareem Ibrahem's. It answers open question 4 with an exact law that is a sum over intermediate images, not a single rank function.

**R59, one row without shifts.** Let D be the matrix with rows the projective points x, columns the projective seeds s, and entry 1 when sx ≠ 0. Then D Dᵀ = q^(n−2)(I + (q − 1)J), with eigenvalues q^(n−2) and q^(2n−2), so D is invertible. Hence the probabilities Pr\[sx ≠ 0\] over all directions determine the law of the seed up to scalar multiples, together with the mass at 0. They cannot separate s from a multiple of s. The count is Kareem Ibrahem's.

**R60, one row with affine shifts.** With p(x, a) = Pr\[sx = a\] and H = (q^(n−1) − 1)/(q − 1),

Pr\[s = s₀\] = q^(1−n)·(Σ p(x, s₀x) − H), the sum over the projective points x.

The q^n − 1 independent observations are as many as the unknowns. The formula is Kareem Ibrahem's; it is an inversion of the finite Radon transform.

**R61, a blow-up of the alternating space.** Every member of the space of alternating 3 × 3 matrices is singular, over every field, while its Hall bound is 3. Replace the three coordinates by the 2 × 2 matrices I, E₁₂ and E₂₁. The 6 × 6 matrix that results has rank 6 over every field: its Schur complement is E₂₁E₁₂ − E₁₂E₂₁ = diag(−1, 1). The example is Kareem Ibrahem's.

**R62, seeds from one parameter.** Let several linear sketches take the seeds θ\_j = A\_j θ for one uniform θ, and let E\_j(U) be the functionals of the j-th sketch on U. Then Pr\[all the sketches kill U\] = q^(−ρ), with ρ the dimension of Σ\_j A\_j\*E\_j(U), and R2 gives the kernel law of the stack. The statement is Kareem Ibrahem's.

### What the additions give in combination

**R63, which tests determine the law of the parameter (R60 with R45 and R1).** Let θ have any law P on Θ. The law of the restriction of T\_θ to U, read modulo N, determines the Fourier coefficients of P at the frequencies in E(U), and no others. So a collection of test subspaces determines P exactly when the spaces E(U) cover the dual of Θ, and the test on U carries q^ρ(U) − 1 independent numbers.

- One row: the lines give classes of q − 1 frequencies that split the nonzero frequencies, each once. That is R60 with no redundancy, and R59 is the same count without the shift, which sees one number for each class.
- A matrix T with an arbitrary law: the tests on subspaces of dimension j reach exactly the frequencies of rank at most j. So the laws of Tx for single vectors x never determine the law of T when it has two or more rows and columns. Over F₂, the uniform law on 2 × 2 matrices and that law plus (−1)^(T₁₁ + T₂₂)/64 have the same law of Tx for every x.
- Shifted injectivity (R38, R45) is a coarser observable, one number for each shift. It determines the law exactly when the transform of the indicator of the good members has no zero, as for all matrices (R38) and for the family of R57.

**R64, the dual family (R56 with R1 and R2).** For uniform members of a matrix space C of m × n matrices and of its dual,

Pr\[a member of the dual kills U\] = q^(dim C − m·dim U)·Pr\[a member of C kills U⊥\].

With R2 the kernel law of the dual space follows from the kill counts of C on orthogonal complements. For the Krylov family the dual is the space of the relations Σ\_i Z^i r\_iᵀ = 0 among m rows. This is the lattice form of the MacWilliams identities for rank-metric codes ([Ravagnani 2016](https://doi.org/10.1007/s10623-015-0077-3), not read in full).

**R65, a polymatroid over Z/N (R55 with R56).** Over Z/N the function λ(U) = log |D(U)| is monotone and submodular on the lattice of submodules, and λ(U) ≤ m·log |U|. The proof of R56 uses only that kill sets are subgroups, so it carries over.

**R66, two seeds on one vector (R58 with R3 and R56).** With E\_x the set of the vectors A R\_t x,

Pr\[Bx = 0\] = q^(−ρ\_R(x))·Σ q^(−ρ\_L(y)), the sum over the y in E\_x.

Summed over the nonzero x of W this is the mean number of nonzero kernel vectors of B in W, which is at least q − 1 times the probability that B is not injective on W. In the other direction, monotonicity (R56) gives Pr\[B U ≤ N\] ≥ q^(−ρ\_L(J\*, N)), with J\* the span of all the images A R\_t U.

**R67, blow-ups, stacks and the Hall bound (R61 with R24 to R26 and R42).** Replace the parameters of a family by d × d matrices. On W ⊗ F^d the rank of every such blow-up is at most d·h(W), and the largest is at least d·g(W), where g is the largest rank of a member on W and h the Hall bound. If some blow-up is injective on W ⊗ F^d, then a stack of d members is injective on W, so d\*(W) ≤ d. For the alternating 3 × 3 space the numbers are g = 2, h = 3, the blow-up of R61 with rank 6, and a stack of two members of rank 3. A blow-up is therefore a repair at least as demanding as a stack, and unlike a stack it keeps the ratio of outputs to inputs. Whether some blow-up always reaches d·h is the subject of the theory of the noncommutative rank; it is not derived here.

**R68, sketches with gaps (R62 with R2).** For the rows sZ^i with i in any finite set S and a uniform seed, the kill law and the kernel law hold with D\_S(U) = Σ Z^i U, the sum over i in S, in place of D(U). Windows, and stacks of windows of one sequence under a random seed, are the case of intervals.

**Tests.** E47 enumerates every seed, parameter or pair of seeds of each case: R55 in 20 cases over Z/4, Z/8, Z/9, Z/6 and Z/12 with 729 submodules; R56 and its dual on 21 random families over F₂ and F₃; R57 for the six α; R58 on 252 events (U, N); R59 and R60 in six cases; R61 over four fields, with all 4,096 blow-ups over F₂; R62 in 198 cases; and R63 to R68. Its 32 checks pass. In the test of R67 the ten random spaces had full rank, so the alternating space is the only case there in which the three numbers differ.

**Status.** R55, R58, R62, R65, R66 and R68 are derived here. R56 and R64 are known in the theory of rank-metric codes and are derived again. R59, R60 and R63 are inversions of a finite Radon transform and its Fourier form, which are classical in substance; no source was searched for. R57 and R61 are examples. No literature search was made for these fourteen results beyond the four sources named, and none of the four was read in full. Lean: the two steps of R56, that kill sets decrease and that the kill set of a sum is the intersection, are the theorems killSet\_anti and killSet\_sup; R61, R62, R65 and R68 have the theorems that the Formal verification section names, added on 16 December 2026; the other nine results have no Lean theorem.

## Additions of 13 December 2026, second set: R69 to R75

Kareem Ibrahem proposed two further statements after R63. Both were checked, extended and tested (R69, R70). At his request the combinations were then read through the tensor of the family, in the vocabulary of the section "The family as a tensor". That reading adds five results (R71 to R75). R72 concerns the Krylov family, and the other six hold for every linear family. None of the seven uses list C.

| Earlier addition | In the tensor reading | Used in |
| --- | --- | --- |
| R55, R65 | The cut at the parameter site over Z/N, with the logarithm of the size of an image in place of a rank | none |
| R56, R64 | ρ on subspaces is the rank function of the span of the slices. The dual family is the kernel of the flattening that maps input ⊗ output functionals to the dual of the parameter | R74 |
| R58, R66 | Two tensors contracted along a wire | R75 |
| R59, R60, R63 | The same flattening sends the elements of rank one to the frequencies that line tests see | R69, R74 |
| R61, R67 | The product with the family of all d × d matrices, which is two wires at the parameter site | R73 |
| R62, R68 | A stack restricted along a linear map of the parameter site. For the Krylov family it is a subspace of row polynomials | R72 |

**R69, which expectations the observations determine (R63 with R2, R38 and R45).** Let θ have an unknown law P on Θ, let g be a known function, and let Q(P) be the mean of g(θ). Suppose the laws of linear readouts L\_i θ are observed. Let Ω be the union of the images of the adjoints L\_i\*, a union of subspaces of the dual of Θ. By R63 the observations are the Fourier coefficients of P on Ω, and

```math
Q(P)=\frac{1}{|\Theta|}\sum_{\xi}\widehat P(\xi)\,\widehat g(-\xi),\qquad
Q(P)\ \text{is determined by the observations}\iff \widehat g\ \text{vanishes outside}\ \Omega .
```

The criterion, the formula and the proof, which perturbs the uniform law at an unobserved frequency, are Kareem Ibrahem's. The rest is added here.

- **Without transforms.** The condition says that g is a sum of functions of the single readouts, g = Σ f\_i(L\_i θ). Then Q(P) = Σ E f\_i(L\_i θ), and the functions g that are determined form a space of dimension |Ω|.
- **Joint observation.** The joint law of two readouts reaches the sum of their two frequency spaces. Their separate laws reach only the union.
- **Any observations.** If the numbers observed are the means of the functions in a set 𝒪, then Q(P) is determined exactly when g lies in the span of 𝒪 and the constants. Kill probabilities determine exactly the means of the functions of the relative kernel, which is R2 read as a statement about spans. Shifted injectivity (R38, R45) determines Q(P) exactly when ĝ vanishes at every zero of the transform of the indicator of the good members.
- **Preservation needs the whole restriction.** Let T be a random m × n matrix with any law and W a subspace of dimension k ≤ m. By R38 the transform of the indicator of injectivity on W is nonzero at every frequency with row space in W. So linear readouts determine Pr\[T injective on W\] only when they determine the whole law of the restriction of T to W. The laws of the restrictions to all proper subspaces of W do not: the two laws of R63 give 3/8 and 13/32. Those laws together with the single number Pr\[TW = 0\] do, by R2.
- **Moments.** The transform of the number of d-dimensional subspaces of the kernel is positive on the frequencies of rank at most d with row space in W and zero elsewhere. So the moment S\_d of R70 is determined by the tests of dimension d and by no tests of smaller dimension.

**R70, the truncated sum and its sandwich (R2 with R3).** Let T be a random linear map with any law, W a subspace of dimension k, and δ the dimension of the kernel of T on W. Let S\_d be the sum of Pr\[TU = 0\] over the subspaces U of W of dimension d, and B\_j the sum of (−1)^d q^C(d,2) S\_d over d ≤ j. By R2, p\_W = Pr\[δ = 0\] = B\_k. For every j

```math
B_j-p_W=(-1)^{j}\,q^{\binom{j+1}{2}}\ \mathbb E\Bigl[\mathbf 1_{\delta>j}\binom{\delta-1}{j}_{\!q}\Bigr],\qquad\text{so}\qquad B_{2r+1}\ \le\ p_W\ \le\ B_{2r}.
```

The statement and its proof from the finite q-binomial identity are Kareem Ibrahem's. That identity is the Lean theorem q\_bonferroni, for every j, and R3 is the case j ≤ 2. Tests of dimension at most j give S\_1, …, S\_j and hence B\_0, …, B\_j, although they do not determine p\_W (R69). The rest is added here.

- **Equality.** B\_j = p\_W exactly when δ ≤ j with probability 1.
- **Interpolation.** Let N = (q^δ − 1)/(q − 1) be the number of points of the kernel. The truncated sum is the mean of the product of 1 − N/\[i,1\]\_q over i = 1, …, j. This is the polynomial of degree j in N that equals 1 at N = 0 and vanishes at the numbers of points of the spaces of dimension 1 to j.
- **Sharper bounds from the same data.** A polynomial of degree at most j in N that lies above, or below, the indicator of N = 0 at the values that N takes gives a bound from S\_1, …, S\_j. From S\_1 alone, 1 − S\_1 ≤ p\_W ≤ 1 − S\_1/\[k,1\]\_q.

From S\_1 and S\_2, with a = \[t,1\]\_q and b = \[t+1,1\]\_q for any t from 1 to k − 1,

```math
1-S_1+\frac{q(q+1)}{[k,1]_q}\,S_2\ \le\ p_W\ \le\ 1-S_1\Bigl(\frac1a+\frac1b\Bigr)+\frac{S_1+q(q+1)S_2}{ab}.
```

The case t = 1 on the right is B\_2. Each bound is attained: the two upper bounds on the laws whose kernel dimensions lie in {0, k} and in {0, t, t + 1}, and the lower bound on those in {0, 1, k}.

**R71, three slicings of one tensor (R1 and R24 read at each site).** Write T(θ, x, y) for the value of the output functional y on T\_θ x. For subspaces A of parameters, U of inputs and B of output functionals, let T(U ⊗ B) be the span of the functionals θ ↦ T(θ, u, b), and define T(A ⊗ U) and T(A ⊗ B) in the same way. A uniform element of one site kills a pair of subspaces of the other two sites with a probability fixed by the dimension of the image of the pair:

```math
\Pr_\theta[T(\theta,U,B)=0]=q^{-\dim T(U\otimes B)},\qquad
\Pr_y[T(A,U,y)=0]=q^{-\dim T(A\otimes U)},\qquad
\Pr_x[T(A,x,B)=0]=q^{-\dim T(A\otimes B)} .
```

The first is R1, with B the functionals that vanish on N. One tensor is therefore three families, one for each site that carries the random element, and every law of this report holds for each of them.

- **The cut ranks are the three kill exponents.** At the full spaces the three exponents are ρ, σ and ι. Exchanging the parameter site with the output site exchanges ρ with σ and keeps ι. In the output slicing a uniform functional y gives the member w ↦ T(·, w, y), and the kill exponent of U is σ(U), the quantity from which the Hall bound of the original family is built.
- **The first moment is shared.** The mean size of the kernel on W is the same in the parameter slicing and in the output slicing: it is the sum of q^(−ρ(w)) over the w in W. The second moments differ; they sum q^(−ρ(U)) and q^(−σ(U)) over the planes U. In the vocabulary of tensors, 1 + (q − 1)S\_1 is q^k times the bias of the restricted tensor, and its analytic rank is k − log\_q(1 + (q − 1)S\_1) ([Lovett 2019](https://doi.org/10.19086/da.8654), not read in full).
- **Krylov family.** The output slicing of the sketch with m rows is the family of the matrices b(Z), for a uniform polynomial b of degree below m. Hence σ(U) = min(m, deg μ\_U), with μ\_U the minimal polynomial of Z on U.

With κ\_b the dimension of W ∩ ker b(Z), the first moment of a Krylov sketch on W is

```math
\mathbb E\,\bigl|\ker O_m(Z,s)\cap W\bigr|=q^{-m}\sum_{\deg b<m}\bigl|W\cap\ker b(Z)\bigr|,\qquad
S_1=q^{-m}\Bigl([k,1]_q+\sum_{b\neq 0}[\kappa_b,1]_q\Bigr).
```

The first term is the value of S\_1 for a family of strength 1. The excess comes from the nonzero polynomials b of degree below m that share a factor with χ and whose b(Z) has a kernel vector in W.

**R72, the Krylov tensor is a multiplication tensor (R62 and R68 with the algebra of mechanism 2).** Let Z be nonderogatory with a cyclic vector x₀, let 𝔸 = F\_q\[t\]/(χ), and identify the input a(Z)x₀ with a. For a subspace B of 𝔸 take the sketch with the rows s·b(Z), b in a basis of B. Its kill exponent on a subspace U is the dimension of a product of subspaces of 𝔸:

```math
\rho_B(U)=\dim(B\cdot U),\qquad B\cdot U=\operatorname{span}\{\,bu:\ b\in B,\ u\in U\,\}.
```

Windows are B = span(1, t, …, t^(m−1)), which is A10, and rows with gaps are spans of other powers of t (R68).

- **Exchange.** B·U = U·B. The seeds for which the rows from B kill U are exactly the seeds for which the rows from U kill B.
- **A lower bound for every choice of rows.** Let χ be irreducible of prime degree n. Then ρ\_B(U) ≥ min(n, dim B + dim U − 1) for all B and U. This is the linear form of the Cauchy–Davenport and Kneser theorems ([Hou, Leung and Xiang 2002](https://doi.org/10.1006/jnth.2002.2793), not read in full; the statement is taken from [Bachoc, Serra and Zémor 2017](https://doi.org/10.1017/S0305004117000044), read in part in the [arXiv version](https://ar5iv.labs.arxiv.org/html/1501.00602)). So no m independent polynomial rows, with or without gaps, are killed on a subspace of dimension d with probability above q^(−(m+d−1)), as long as m + d − 1 ≤ n. For windows the bound needs no theorem and no primality, because D\_j(U) grows strictly with j until it is invariant.
- **Where it is attained.** In the same setting let m, d ≥ 2 and m + d ≤ n − 1. For windows, ρ(U) = m + d − 1 exactly on the Krylov subspaces span(y, Zy, …, Z^(d−1)y), which number (q^n − 1)/(q − 1), and every other subspace of dimension d has exponent at least m + d. R77 proves this statement for windows for irreducible χ of any degree, whenever m ≥ 2 and m + d ≤ n. For general rows, equality forces B and U to be spanned by geometric progressions with a common ratio (Bachoc, Serra and Zémor 2017, Theorem 3). The rows 0, 2, 4 are a progression of ratio t², and equality holds exactly on the Krylov subspaces of Z². For q = 2 and χ = t⁷ + t + 1 the rows 0, 1, 3 have least exponent m + d, on planes and on subspaces of dimension 3. The rows 0, 1, 4 attain m + d − 1, because 1, t, t⁴ span t·(1, t³, t⁶) modulo χ. Whether gaps raise the least exponent therefore depends on χ and not on the exponents alone.
- **Composite degree.** When 𝔸 has subfields, the bound loses the dimension of the subfield that stabilizes B·U (Hou, Leung and Xiang). For the degrees 4 and 6 over F₂, 140 of the products tested fall below m + d − 1. All of them have rows that span a subfield H or H + tH; none has random rows and none is a window.

**R73, a blow-up is a product with the full matrix family (R61 and R67 with R24 and R26).** The blow-up of size d is the Kronecker product of the family with the family of all d × d matrices. In the vocabulary of R26 that is two wires leaving the parameter site.

- **Cut ranks and Hall bound.** (ρ, ι, σ) becomes (d²ρ, dι, dσ), and the Hall bound becomes d·h.
- **It contains the field extension.** F\_(q^d) is a subfield of the d × d matrices over F\_q, and the blow-ups with blocks in that subfield are the members over F\_(q^d). With G\_d the largest rank of a blow-up of size d,

```math
d\,g_{\mathbb F_q}(W)\ \le\ d\,g_{\mathbb F_{q^d}}(W)\ \le\ G_d(W)\ \le\ d\,h(W).
```

- **One repair for two obstructions.** The chain of R24 has two strict inequalities, the small field and the singular space. A blow-up repairs the first through the subfield and the second through blocks that do not commute. On the F₂ instance of the obstruction table the 256 blow-ups by F₄ are the 256 seeds over F₄, and 96 of them are injective. On the alternating space no blow-up by a field is injective, and the blow-up of R61 is.
- **It contains the stack.** A member over F\_(q^d), restricted to the inputs over F\_q, has the kernel of the stack of its d coordinate members. A stack of d seeds (R26) is therefore one seed over F\_(q^d) read on rational inputs, and the law of R26 with dρ is R2 over F\_(q^d).
- **What is known beyond this.** Over an infinite field a space of k × k matrices with Hall bound k has an invertible blow-up of size at most k − 1 ([Derksen and Makam 2017](https://doi.org/10.1016/j.aim.2017.01.018), read in the abstract: the invariants of degree k² − k define the null cone). Over small fields the regularity lemma behind such statements fails ([Derksen and Makam 2020](https://doi.org/10.1080/00927872.2019.1684507), abstract only). Whether G\_d = d·h for some d over every F\_q is not derived here.

**R74, frequencies have a rank (R63 and R69 with the tensor; R38, R64 and R70 for all matrices).** The tensor maps an element C of input ⊗ output functionals to a frequency of the parameter, ξ\_C(θ) = Σ C\_ij·y\_j(T\_θ x\_i). Call the least rank of such a C the rank of the frequency. The frequencies of rank one are the functionals θ ↦ y(T\_θ x).

- **Tests see ranks.** The law of the block of T\_θ on the inputs U and the output functionals B determines the Fourier coefficients of P on T(U ⊗ B). Tests on inputs of dimension j therefore reach exactly the frequencies of rank at most j. So do tests that read j output functionals on all inputs, because the rank of C does not distinguish the two sides. The laws of the restrictions to j-dimensional subspaces and the laws of the j-row compressions of the output determine the same expectations.
- **Krylov family.** The frequencies of the block (U, B) are the product B·U of R72. With windows every frequency has rank at most 1, which is R60.
- **Spectral masses.** For all m × k matrices with any law, let A\_r be the sum of the Fourier coefficients of the law over the frequencies of rank r. The moments of R70 and these masses are related by a triangular transform, so S\_0, …, S\_j and A\_0, …, A\_j carry the same data, and p\_W is one fixed combination of the masses:

```math
q^{md}S_d=\sum_{r\le d}\binom{k-r}{d-r}_{\!q}A_r,\qquad
p_W=q^{-mk}\sum_{r=0}^{k}\varphi_r A_r,\qquad \varphi_r=(-1)^{r}q^{\binom k2}\prod_{j=m-k+1}^{m-r}\bigl(q^{j}-1\bigr).
```

- **Two estimates from tests of dimension at most j.** Cutting the last sum at rank j gives an estimate Q\_j of p\_W. It is exact for every law without spectral mass above rank j, for instance a law that is fixed on a j-dimensional subspace and uniform beyond it, and Q\_0 is exact for the uniform law. The truncated sum B\_j of R70 is a bound of known sign for every law and exact only when δ ≤ j. Neither determines p\_W for j < k (R69).

**R75, a composition is a chain (R58 and R66 at any depth).** Let independent linear families L¹, …, L^r compose to x ↦ L^r ⋯ L¹ x, each with its own uniform seed; a fixed matrix between two of them can be absorbed into a family. For a subspace U put J\_0 = U and let J\_i be the image of J\_(i−1) under the i-th member. The J\_i form a Markov chain on subspaces with

```math
\Pr[J_i=J'\mid J_{i-1}=J]=\sum_{I\le J'}\mu(I,J')\,q^{-\rho_i(J,I)},
```

where ρ\_i(J, I) is the kill exponent of the i-th family for sending J into I. The law of the last image is the product of these matrices, and the relative kernel law of the composition follows as in R58. For a vector x the probability that the composition kills x is f\_1(x), where f\_(r+1) is the indicator of 0 and f\_i(y) = q^(−ρ\_i(y)) Σ f\_(i+1)(z), the sum over the z in the image of the evaluation at y. This is R66 at any depth. In the tensor reading a composition is a contraction along wires: the seeds sit at different sites of a path, the composition is not linear in them jointly, and the single exponent of R1 becomes a sum over the states of the wires.

**Tests.** E48 enumerates the seven results in 51 checks, in exact arithmetic and with the standard library only. R69: 30 sets of one to three readouts on five small spaces, with 140 functions and 60 pairs of laws that the observations cannot separate; the span of the kill indicators in seven families, in which 75 kernels occur; the laws of the restrictions for four families of all matrices; shifted injectivity for four Krylov families. R70: the identity for q ≤ 9 and δ, j ≤ 9, and 39 laws on the matrices of six shapes, among them laws on prescribed kernel dimensions for the cases of equality. R71: 24 tensors of eight shapes with 1,722 kill events, and seven Krylov families with 225 subspaces. R72: 60 pairs (B, U) in five algebras, 313,769 products of subspaces for irreducible χ of degree 5 and 7 over F₂ and of degree 5 over F₃, and 36,503 products in the degrees 4 and 6 over F₂. R73: the instance of the obstruction table, the alternating space and five random families, each with every blow-up of size 2. R74: 12 tensors, and 22 laws on all matrices of five shapes. R75: four chains of two or three families, started at 39 subspaces and compared with every tuple of seeds. The two bounds of R72 that rest on published theorems are confirmed here only in the cases listed.

**Status.** R69 and R70 are Kareem Ibrahem's statements. In substance R69 is the duality between observed marginals and sums of functions of them, and R70 is the Bonferroni inequalities in q-form. No source was searched for either, and their refinements are derived here. R71 is R1 read at each site; the name analytic rank is from the literature, and the formula for Krylov families is derived here. In R72 the identification with products is the algebra of mechanism 2, the exchange is derived here, and the two bounds are published theorems applied to it, not read in full, as marked. R73 is derived here except for the two cited statements, which were read in the abstract only. R74 and R75 are derived here from R38, R58, R63, R66 and R69; the spectral masses are sums over the classes of the scheme of bilinear forms, which R38 already uses. Lean: the identity of R70 is the theorem q\_bonferroni. The other six results have no Lean theorem. The tensor notions used in R71 to R75 are the standard ones: flattenings, restriction, products with wires, contraction, the rank of an element and the bias. The preprint named in the section "The family as a tensor" was searched again for them by keyword, not read again. It treats wires, prices and contractions, and it has no passage on blow-ups, the noncommutative rank or the analytic rank. None of its theorems is used.

## Additions of 13 December 2026, third set: R76 to R79

Kareem Ibrahem proposed a law for successive evaluations of one uniform parameter. It was checked, extended and tested (R76), and then read in a linear family together with the earlier results (R77). He then proposed the change of measure between one shared parameter and fresh parameters, with an example. Both were checked and extended (R78, R79). None of the four results uses list C.

**R76, the overlap law (P1 applied step by step).** Let θ be uniform on a vector space Θ over F\_q. An evaluation reads the values of the linear functionals in a subspace of the dual of Θ. Let U\_i be the span of the functionals read in the first i evaluations and V\_i the space read by the next one, which may depend on the outputs so far. Put

```math
\omega_i=\dim(U_i\cap V_i),\qquad \delta_i=\dim V_i-\omega_i .
```

Given any history, every feasible next output has probability q^(−δ\_i). Under a fresh independent parameter it has probability q^(−dim V\_i). So the two are in the exact ratio

```math
\frac{P_{\mathrm{shared}}}{P_{\mathrm{fresh}}}=q^{\omega_i}.
```

The two quantities, the law and the ratio are Kareem Ibrahem's. The rest is added here.

- **Feasible outputs.** An output is feasible when it agrees with the history on U\_i ∩ V\_i. There are q^(δ\_i) feasible outputs, so the conditional law is uniform on a coset. For a fixed schedule the histories give exactly q^(ω\_i) different conditional laws: the past acts on the next evaluation through ω\_i coordinates and no more.
- **Transcripts.** Every transcript that occurs has probability q^(−Σδ\_i). This holds for adaptive schedules too, with the δ\_i read along the path. For a fixed schedule Σδ\_i = dim Σ V\_i, and the sum of the overlaps, Σ dim V\_i − dim Σ V\_i, does not depend on the order of the evaluations. The outputs are jointly uniform exactly when every overlap is 0. In general the joint output is uniform on q^D of the q^S possible values, with D = dim Σ V\_i and S = Σ dim V\_i, at total variation distance 1 − q^(D−S) from the joint output with fresh parameters.
- **Information.** For a fixed schedule and with logarithms to base q, dim V\_i is the entropy of the next output, δ\_i its conditional entropy given the history, and ω\_i their mutual information. The law says more than these averages: the information density equals ω\_i at every feasible outcome.
- **The rule for one Toeplitz seed.** In the AARD finding *Reusing one Toeplitz seed: an exact rule for joint uniformity* the outputs of d nonzero inputs, each output of length k, are uniform on a space of dimension D. The sum of the overlaps is kd − D, the distance from uniform stated there is the distance above, and joint uniformity is the case without overlap. R76 is the step-by-step form of that rule for every family that is linear in its seed. That finding is not used in the proof.
- **Paths and terminal quantities.** R92 reads the law along a path of a branching recursion, adds a terminal read-out, and treats branches that only test for zero.

**R77, overlap in a linear family (R76 with R2, R18, R19, R38, R45, R56, R62, R72 and R75).** Reading T\_θ on a subspace A of inputs is an evaluation of the space E(A), of dimension ρ(A). For two subspaces the overlap is

```math
\omega(A,B)=\rho(A)+\rho(B)-\rho(A+B)=\dim\bigl(E(A)\cap E(B)\bigr)\ \ge\ \rho(A\cap B).
```

- **The defect of modularity is information.** The inequality is R56. The difference ω(A, B) − ρ(A ∩ B) is the mutual information of the restrictions to A and to B, given the restriction to A ∩ B. It is 0 for the family of all matrices. For two points of a family of strength 1 it is 2m − ρ(L), with L the line through them; this is the quantity through which the algebra enters at second order in the remark after R10.
- **Kill events.** Pr\[A and B both killed\] = q^(ω(A,B))·Pr\[A killed\]·Pr\[B killed\]. This is R18 with its factor named: the excess over independence is q to the overlap. Injectivity events have no fixed sign (R19).
- **Conditioning is a shift.** Given the restriction of T\_θ to A, the parameter is uniform on a coset of the kill set of A. On B the member is then a fixed map plus a uniform member of the subfamily parameterized by that kill set. So the restriction to B is uniform on q^(ρ(A+B)−ρ(A)) maps, and the histories give q^(ω(A,B)) different laws. A subspace V of B is killed, given the history, with probability q^(ω(A,V)−ρ(V)) when the history vanishes on E(A) ∩ E(V), and with probability 0 otherwise. R2 then gives the conditional kernel law on B: the probability that B is preserved is the sum of (−1)^(dim V)·q^(C(dim V, 2)) times these probabilities over the subspaces V of B. These are the shifted injectivity probabilities of R38 and R45 for that subfamily.
- **Shared against fresh seeds.** For the stack of R62, with seeds A\_j θ from one parameter, every kill probability is q^Ω times its value for independent seeds, with Ω = Σ dim A\_j\*E\_j(U) − dim Σ A\_j\*E\_j(U). In a Krylov sketch the i-th row reads Z^i U. So Pr\[U killed\] is the product of the q^(−δ\_i) with δ\_i = dim D\_(i+1)(U) − dim D\_i(U), and against rows with independent seeds the exponent of sharing is Σ dim Z^i U − dim D\_m(U).
- **Rows have diminishing returns.** For every Z and every U the δ\_i never increase with i, because Z maps D\_i(U)/D\_(i−1)(U) onto D\_(i+1)(U)/D\_i(U). So dim D\_m(U) is concave in m: each further row of a Krylov sketch adds at most as many new constraints as the row before it. For any Z a row adds no new constraint only when D\_i(U) is already Z-invariant, and the second row adds at most one exactly when U is the sum of a Z-invariant subspace and a chain c, Zc, …, Z^(r−1)c.
- **Two inputs under one Toeplitz seed.** Read the inputs u₁ and u₂ as polynomials with greatest common divisor g, and let k be the output length. The total overlap is max(0, k − max(deg u₁/g, deg u₂/g)). Statement (v) of the Toeplitz finding is the case of overlap 0.

**Windows and Krylov subspaces in every degree.** Let χ be irreducible of any degree n, and let m ≥ 2 and m + d ≤ n. Then dim D\_m(U) ≥ m + d − 1 for every subspace U of dimension d, with equality exactly on the Krylov subspaces span(c, Zc, …, Z^(d−1)c), which number (q^n − 1)/(q − 1). So a window of m rows kills a subspace of dimension d with probability q^(−(m+d−1)) on the Krylov subspaces and at most q^(−(m+d)) on every other. R72 has this for prime degree, with m, d ≥ 2 and m + d ≤ n − 1, from the theorem of Bachoc, Serra and Zémor. For windows the increments give it without those conditions. For rows with gaps R72 stays as it is.

**Adaptive inputs.** If the inputs are chosen one at a time, each from the outputs so far, R76 applies unchanged. After inputs that span A the history is the restriction of T\_θ to A, and the seed is uniform on a coset of the kill set of A, whatever the strategy. Adaptivity changes which subspace is spanned and nothing else. Of the ρ(v) independent symbols of the next output T\_θ v, ω(A, v) are fixed by the history and ρ(A + v) − ρ(A) are free. For all m × n matrices nothing is fixed when v lies outside A. For a Krylov sketch the input Zu after u has at most one free symbol.

**Iterating one member.** Let the members be square, and let x\_(i+1) = T\_θ x\_i from a fixed x\_0. This is an adaptive schedule in which step i reads E(x\_i). So every orbit x\_0, …, x\_r that occurs has probability q^(−ρ(X)), with X the span of x\_0, …, x\_(r−1). With a fresh member at every step, which is a composition of independent families as in R75, the same orbit has probability Π q^(−ρ(x\_i)). The ratio is q to the sum of the overlaps of x\_i with the span of its predecessors: Kareem Ibrahem's ratio, multiplied along the orbit. For all n × n matrices the overlap is 0 while x\_0, …, x\_i are independent. Up to the first linear dependence the orbit under one uniform matrix has the law of independent uniform vectors, and from the first dependence on it is determined. That case is well known.

**R78, shared against fresh parameters: the weight q^Ω (R76 summed over trajectories).** Run one schedule in two ways: with one uniform parameter for all steps, and with an independent uniform parameter at every step. A trajectory γ is the list of the outputs. Kareem Ibrahem defined the cumulative overlap of a trajectory and stated the three formulas that follow.

```math
\Omega(\gamma)=\sum_i\omega_i,\qquad P_{\mathrm{shared}}(\gamma)=\mathbf 1_{\mathcal F}(\gamma)\,q^{\Omega(\gamma)}\,P_{\mathrm{fresh}}(\gamma)
```

Here F is the set of feasible trajectories, those that one parameter can produce. For every event E of the trajectory, such as a terminal outcome,

```math
P_{\mathrm{shared}}(E)=\mathbb E_{\mathrm{fresh}}\!\left[\mathbf 1_E\,\mathbf 1_{\mathcal F}\,q^{\Omega(\gamma)}\right],\qquad \frac{P_{\mathrm{shared}}(E)}{P_{\mathrm{fresh}}(E)}=\mathbb E_{\mathrm{fresh}}\!\left[\mathbf 1_{\mathcal F}\,q^{\Omega(\gamma)}\,\middle|\,E\right],
```

the second when P\_fresh(E) > 0. So the weight 1\_F·q^Ω is the density of the shared law of the trajectory with respect to the fresh law. The overlaps are read along the path, so all of this holds for adaptive schedules. The rest is added here.

- **Weights.** The fresh mean of the weight is 1. Hence P\_fresh(F and Ω = t) = q^(−t)·P\_shared(Ω = t) for every t. A fresh run produces a feasible trajectory of cumulative overlap at least t with probability at most q^(−t).
- **Distances.** The total variation distance between the two laws of the trajectory is 1 − P\_fresh(F), the fresh probability of a trajectory that no single parameter produces. The relative entropy of the shared law with respect to the fresh law is the shared mean of Ω, to base q. The second moment of the weight is the shared mean of q^Ω. For a fixed schedule Ω is constant, and these are the values of R76.
- **Bounds for an event.** Let Ω₋ and Ω₊ be the least and the largest cumulative overlap on the feasible trajectories of E. Then q^(Ω₋)·P\_fresh(E ∩ F) ≤ P\_shared(E) ≤ q^(Ω₊)·P\_fresh(E ∩ F). Sharing never lowers the probability of a set of feasible trajectories, and it gives probability 0 to every event that misses F.
- **Conditioning and tilting.** The shared law is the fresh law conditioned on F exactly when Ω is constant on F, which holds for every fixed schedule. In general it is that conditioned law tilted by q^Ω.
- **In a family.** For the orbit x\_(i+1) = T\_θ x\_i of R77 the fresh process is the chain with an independent member at every step (R75), F is the set of orbits of single members, and Ω(γ) = Σ ρ(x\_i) − ρ(X). So every probability about the orbit under one member is a weighted mean over that chain. A terminal probability can move either way. Among the terminal events tested, sharing gives probability 0 to 718 that are possible with fresh members, a smaller positive value to 851 and a larger one to 1,360.

**R79, return probabilities (R78 with R71, R72 and R77).** Kareem Ibrahem's example is the family T\_a(x) = ax over F\_q, with a uniform and x\_0 = 1. With one parameter x\_k = a^k, and he found

```math
P_{\mathrm{shared}}(x_k=1)=\frac{\gcd(k,q-1)}{q},\qquad P_{\mathrm{fresh}}(x_k=1)=\frac{(q-1)^{k-1}}{q^{k}} .
```

In the terms of R78 the feasible trajectories are the q geometric progressions 1, a, …, a^k. Each has shared probability 1/q, with Ω = k − 1 for a ≠ 0 and Ω = 0 for a = 0. The rest is added here.

**Every target.** For y ≠ 0 the shared probability of x\_k = y is gcd(k, q − 1)/q when y is a k-th power and 0 otherwise, and the fresh probability is (q − 1)^(k−1)/q^k. For y = 0 the shared probability is 1/q and the fresh one is 1 − (1 − 1/q)^k. Sharing multiplies the chance of return by gcd(k, q − 1)·(q/(q − 1))^(k−1), and for k ≥ 2 it lowers the chance of reaching 0.

**The algebra of a Krylov family.** Let 𝔸 = F\_q\[t\]/(χ) with χ = Π f\_i^(e\_i) and deg f\_i = d\_i, and let a be uniform on 𝔸. This is the tensor of R72 with the row polynomial as the parameter and the seed as the output (R71). Let p^v be the exact power of the characteristic p that divides k, and u the number of units of 𝔸. Then

```math
P_{\mathrm{shared}}(a^k=1)=q^{-n}\prod_i \gcd\bigl(k,\,q^{d_i}-1\bigr)\,q^{\,d_i\left(e_i-\lceil e_i/p^{v}\rceil\right)},\qquad P_{\mathrm{fresh}}(x_k=1)=\frac{u^{k-1}}{q^{nk}},\quad u=q^{n}\prod_i\bigl(1-q^{-d_i}\bigr).
```

A repeated factor of χ adds returns only when p divides k.

**All n × n matrices.** Let T be uniform and x\_0 ≠ 0. The order polynomial of x\_0 is the monic μ of least degree with μ(T)x\_0 = 0. It equals a given monic polynomial of degree j ≤ n with probability

```math
w_j=q^{-n}\prod_{i=1}^{j-1}\bigl(1-q^{\,i-n}\bigr),
```

which depends on the degree only. So Pr\[g(T)x\_0 = 0\] = Σ\_j c\_j(g)·w\_j for every polynomial g, with c\_j(g) the number of monic divisors of g of degree j, for j from 1 to n. The return probability is the case g = t^k − 1, and for n = 1 it is the gcd above. The orbit has reached 0 after k steps with probability w\_1 + … + w\_min(k,n).

**Fresh runs do not see the algebra.** In a square family in which every nonzero vector has ρ = n, a fresh member sends a nonzero vector to a uniform vector. So the fresh return probability is (Q − 1)^(k−1)/Q^k, with Q = q^n, for the field of Q elements and for all n × n matrices alike. With one shared member they differ: gcd(k, Q − 1)/Q against the divisor sum, which is larger by (1 − q^(1−n))/Q already at k = 2 when n ≥ 2. As in the remark after R10, the first-order quantity is shared and the algebra enters through the overlaps.

**Tests.** E49 enumerates R76 and R77 in 30 checks, with every parameter enumerated. R76: 20 schedules of three or four evaluations with 74 steps on five small spaces, every order of each schedule, the distance from fresh parameters, and adaptive schedules of depth 3 with 88 transcripts. R77: 2,041 pairs of subspaces in 11 families (random tensors, all matrices, Krylov sketches), of which 1,212 have an overlap above ρ of the intersection; the conditional kill law and preservation probability under 3,289 histories; 99 stacks with shared seeds; the rows s Z^i on 3,874 subspaces for six matrices Z, three of them derogatory or nilpotent, where 1,020 of the 2,127 subspaces examined are an invariant subspace plus a chain; windows for irreducible χ of degree 4 and 6 over F₂, 4 over F₃ and 5 over F₂, in 6,479 cases, of which the 981 with equality are exactly those on Krylov subspaces; 7,600 pairs of inputs under one Toeplitz seed over F₂, F₃ and F₅; and, in 13 square families, 12,419 orbits of 2 to 4 steps, of which 9,235 have a positive total overlap, and 657 transcripts of adaptive inputs.

**Tests of R78 and R79.** E50 enumerates both in 22 checks. R78: 24 schedules of depth 3 or 4, 18 of them adaptive, with 13,946 trajectories under fresh parameters, of which 433 are feasible; 299 events; Ω is not constant on the feasible set in 15 schedules. In 13 square families, 9,724 orbits of 2 to 4 steps and 3,204 terminal events. R79: 26 algebras F\_p\[t\]/(χ) for k up to 24, of which 12 are fields (F₂ to F₁₃ and F₄, F₈, F₉, F₁₆, F₂₅, F₂₇), 5 have a squarefree reducible χ and 9 a repeated factor; and the 20,917 matrices of the sizes 2 × 2 over F₂, F₃ and F₅ and 3 × 3 over F₂ and F₃, for k up to 12.

**Status.** R76 is Kareem Ibrahem's statement. In substance it is the chain rule for linear functions of a uniform vector over a finite field, which is elementary; no source is cited for it. R77 is derived here from R76 and the results named. The dimensions of block Krylov spaces are studied in numerical linear algebra under the name of block grade ([Gutknecht and Schmelzer 2009](https://doi.org/10.1016/j.laa.2008.07.008), not read in full). The statements here on the increments and on the equality case for windows are proved in the [Proofs tab](proofs.md) and are not taken from that paper. Lean: the step of R76, that all nonempty fibres of a homomorphism have the size of the kernel, is the theorem fiber\_card\_eq\_ker\_card. For R77 the overlap formula and the lift of two kill events are the theorems overlap\_eq and overlap\_lift\_family, for every linear family; the items listed under R77 are not formalized.

**Status of R78 and R79.** R78 is Kareem Ibrahem's statement. It is the change of measure between the two laws of the trajectory, with the density supplied by R76. The items added under it are general properties of a density, specialized to this one. In R79 the example and its two values are his, and they rest on the count of k-th roots of unity in a cyclic group, which is classical. The closed form for F\_q\[t\]/(χ) and the law of the order polynomial under a uniform matrix are derived here and are elementary. The analyses of Krylov sequences over finite fields found in one search fix the matrix and draw the vectors, as in [Brent, Gao and Lauder 2003](https://doi.org/10.1137/S089548010139388X). No source was located for a uniform matrix and a fixed vector. Lean: the two counts of R79 are the theorems return\_shared\_count and return\_fresh\_count. For R78 the lift of one step is the theorem overlap\_lift, beside the step of R76; the product along a trajectory is not formalized.

## Additions of 13 December 2026, fourth set: R80 to R83

Kareem Ibrahem defined the interface J\_i = U\_i ∩ S\_i between the evaluations already made and those still accessible. He stated that it carries everything the past passes to the future, and asked which families keep its dimension bounded. R80 checks the statement and adds what follows from it. R81 answers the question for a fixed order of evaluations. R82 treats a linear family whose inputs may come in any order; its general case is open question 12. R83, which he proposed afterwards, carries R80 to a finite abelian parameter group. None of the four results uses list C.

**R80, the interface of past and future (R76 applied to the whole future).** Let a process have states. Each state names the space V of functionals that it reads next, and the output decides the next state. After i steps let U\_i be the span of the functionals read so far, and S\_i the span of the spaces of all states accessible from the current one, the current one included. Put

```math
J_i=U_i\cap S_i .
```

Given the whole history, the law of all future outputs depends only on the current state and on the values of the parameter on J\_i. The interface and this statement are Kareem Ibrahem's. The rest is added here.

- **A chain with memory.** The next interface lies in J\_i + V\_i, with V\_i the space read next, as in R76. So the pair (state, values on J) is updated from itself and the new output, and given the pair the next output is uniform on a coset. The process is a machine with a control state and dim J\_i symbols of memory, fed with fresh uniform symbols.
- **The memory cannot be smaller.** For a fixed schedule the pasts give exactly q^(dim J\_i) different conditional laws of the future. Also dim J\_i = dim U\_i + dim S\_i − dim(U\_i + S\_i), the mutual information of the past outputs and the future outputs to base q.
- **Births and deaths.** For a fixed schedule, from one cut to the next dim J grows by the new constraints of the step, the δ of R76, and falls by the dimensions that are read for the last time.
- **Overlaps.** The overlap ω of the next evaluation is at most dim J\_i. With a fresh parameter at every step the interface is 0. So R78 compares a process with memory to the memoryless process with the same evaluations.
- **Tensor form.** For a fixed schedule the law of the trajectory is a matrix product: one tensor per step, joined to the next by a bond of size q^(dim J\_i).

**R81, a fixed order: a bounded interface is a banded basis (R80 with two flags).** Fix the evaluations V\_1, …, V\_r and their order, and discard the directions of the parameter that no evaluation sees. Call a direction e alive from the first step whose functionals do not all vanish on e to the last such step.

- **(a)** In every basis of the parameter, the number of basis vectors alive across cut i, that is born at or before step i and dying after it, is at least dim J\_i.
- **(b)** One basis attains dim J\_i at every cut at once.

So dim J\_i ≤ c for every i exactly when the parameter has a basis with at most c vectors alive across each cut. In those coordinates the matrix of the evaluations is banded: every output is a linear function of at most c carried symbols and of the symbols born at its step. Equivalently, the outputs are produced by a linear machine with at most c symbols of state, fed with fresh uniform symbols.

- **A known invariant.** For a given order the largest dim J\_i is the width of a linear layout of subspaces ([Jeong, Kim and Oum 2017](https://doi.org/10.1109/TIT.2017.2740283); the abstract and the introduction were read in the [arXiv version](https://ar5iv.labs.arxiv.org/html/1507.02184)). For one functional per step it is the trellis state-complexity of a linear code and the path-width of a represented matroid ([Kashyap 2008](https://doi.org/10.1137/070691152), not read in full). Coding theory knows the basis of (b) as a minimal-span generator matrix ([Kschischang and Sorokine 1995](https://doi.org/10.1109/18.476317), not read). It is proved again in the [Proofs tab](proofs.md).
- **The order matters, and the best order is hard to find.** Reversing the order keeps the widths. Other changes of order can change them. Deciding whether some order has width at most c is NP-complete when c is part of the input, a result of Kashyap reported by Jeong, Kim and Oum. For a fixed field and a fixed c their algorithm finds an order of width at most c, when one exists, in time O(f(c)·n³ + r·m²) for n subspaces of F^r given by m vectors. For one functional per step and a fixed field, the existence of an order of width at most c is characterized by finitely many excluded minors. The same introduction derives this from [Geelen, Gerards and Whittle 2002](https://doi.org/10.1006/jctb.2001.2082) (not read) and says that no way to list them is known.
- **Krylov sequences.** For the outputs s·Z^i u, i < m, of one input, dim J\_i is at most g, the degree of the order polynomial of u (R79). If Z is invertible, dim J\_i = min(i, g) + min(m − i, g) − min(m, g), which is g in the middle of a long run. The memory of a Krylov sequence is its linear complexity.
- **One Toeplitz seed.** For one input the interface is 0 at every cut. For two inputs with k outputs each let μ = max(deg u₁/g, deg u₂/g), as in R77. If the outputs of the two inputs are read in step, dim J\_i = (k − μ)⁺ − (i − μ)⁺ − (k − i − μ)⁺, with x⁺ = max(x, 0). That is at most min(μ, k − μ). Reading one input after the other gives (k − μ)⁺ at the boundary, the total overlap of R77. Interleaving is better whenever k > 2μ.

**R82, a family under every order of inputs (R77 with R80).** In a linear family let the inputs read so far span A, and let the inputs still accessible span B. Then J = E(A) ∩ E(B), and dim J is the overlap ω(A, B) of R77. Take A and B independent, A ∩ B = 0: a common input would only be read twice. Let c be the largest ω(A, B) over such pairs, n the dimension of the inputs, and M the space of the members.

- **Monotone.** ω(A, B) does not grow when A or B is made smaller, nor when a linear map is applied to the outputs.
- **No interface.** Let n ≥ 2. Then c = 0 exactly when M consists of all linear maps into a subspace Y\_0 of the outputs. Among linear families only the full matrix families are memoryless on new inputs.
- **One output symbol.** A family of d independent functionals on the inputs has c = min(d, n − d). This is also its distance to the nearer of the two full families, the zero family and all functionals.
- **Near a full family.** Let F be the family of all maps into Y\_0. If M has c₁ dimensions outside F and misses c₂ dimensions of F, then c ≤ 2c₁ + c₂.
- **Necessary conditions.** ρ varies over the points by at most c. Every functional of the outputs turns M into a one-symbol family of dimension at most c or at least n − c. For every hyperplane H of the inputs and every point b outside H, M contains at least ρ(b) − c independent maps that vanish on H.
- **Not settled.** Let d be the least distance dim(M + F) − dim(M ∩ F) from M to a full family F. The bound for families near a full family gives c ≤ 2d. Whether d is bounded by a function of c alone is open question 12. R101 bounds d in terms of c and q. In the families examined with n ≥ 3, d ≤ 2c. For the symmetric n × n matrices c = ⌊n²/4⌋ and d = n(n − 1)/2, so no bound below 2c holds in general. For n = 2 one family of maps from F₂² to F₂³ has c = 1 and d = 3.

**R83, the interface over a finite abelian group (R80 with R55 and R65).** Replace the parameter space by a finite abelian group G with a uniform element θ, and let the evaluations be homomorphisms. An evaluation φ generates the subgroup V of the character group of G that consists of the characters which factor through φ. It has as many elements as φ has values. Let U and S be the subgroups generated by the past and by the future evaluations, and J = U ∩ S. Kareem Ibrahem proposed that, for a fixed schedule,

```math
I(\text{past};\text{future})=\log|J|,\qquad L=|U\cap V|,
```

where L is the factor by which a feasible next output is more likely than under a fresh parameter. Both hold, by uniformity on cosets and |U + V| = |U|·|V|/|U ∩ V|, as he indicated. The rest is added here.

- **Orders replace dimensions.** With the order of a subgroup in place of q to its dimension, R76, R78 and R80 hold as stated. Given any history the next output is uniform on |V|/|U ∩ V| values. A transcript has probability 1/|U\_r|, and on the feasible trajectories the density of one shared parameter against fresh ones is the product of the lifts, Π|V\_i|/|Σ V\_i|. The law of the future depends on the past through the characters of J only, the pasts give exactly |J| conditional laws, and the next interface lies in J + V.
- **The interface is a group, and it can be a fraction of a symbol.** Over Z/4 read s and then 2s. The interface has order 2, half of one symbol. So the memory is measured by log |J| and not by a rank. R100 computes these orders over Z/p^k from invariant factors.
- **Krylov sketches over Z/N.** For the sketch of R55 the subgroup generated by the evaluations on an input module A is D(A). So the interface between input modules A and B is D(A) ∩ D(B), and Pr\[A and B killed\] = |D(A) ∩ D(B)|·Pr\[A killed\]·Pr\[B killed\], which is R18 over Z/N. The mutual information of the restrictions to A and to B is λ(A) + λ(B) − λ(A + B) for the polymatroid λ = log |D| of R65, and the submodularity of R65 says that it is at least λ(A ∩ B). Given the restriction to A, the module B is killed with probability |D(A) ∩ D(B)|/|D(B)| when the history is trivial on D(A) ∩ D(B), and with probability 0 otherwise. With the Möbius function of R55 this gives the conditional kernel law.
- **Without commutativity.** Let θ be uniform on any finite group and be read through an action, θ ↦ θ·x. Let K\_U, K\_V and K\_S be the stabilizers of the past points, of the next point and of the future points. The next output is uniform on the image of the orbit of x under K\_U, and the lift is |G x|/|K\_U x| = |G|/|K\_U K\_V|. For a uniform permutation of n points read at one point after another it is n/(n − i), the law of sampling without replacement. The mutual information of past and future is log(|G|/|K\_U K\_S|), which need not be the logarithm of an integer. The number of conditional laws is the index of the largest subgroup H with H·K\_U K\_S = K\_U K\_S. It is at least |G|/|K\_U K\_S|, with equality exactly when K\_U K\_S is a subgroup. In S₃ read at two points the first number is 3/2 and the second is 3. So the equality of least memory and mutual information in R80 uses commutativity.

**Tests.** E51 enumerates the three results in 20 checks. R80: 18 layered automata whose next state is chosen by the outputs, with 1,263 histories in 261 classes of equal state and equal values on J, of which 179 hold several histories and the largest holds 98; and 100 cuts of 20 fixed schedules. R81: the basis of (b) for 30 schedules with 165 cuts; every order of 12 arrangements of 5 or 6 subspaces, in 9 of which the width depends on the order; 133 Krylov sequences for six matrices Z, four of them invertible; and 4,730 cases of two inputs under one Toeplitz seed, in 1,670 of which interleaving gives the smaller interface. R82: all 6,040 subspaces of the maps from F\_p^n to F\_p^m for seven small sizes, 545 subspaces of the maps from F₂⁴ to F₂², and the symmetric matrices up to n = 4.

**Status.** The interface and the statement of R80 are Kareem Ibrahem's. R80 and R81 describe a known object: for a fixed order the numbers dim J\_i are the widths of a linear layout of subspaces, and for one functional per step the state-complexity profile of a trellis. The works are cited in R81. Added here are the reading as the least memory of a process with one shared parameter, the automaton form of R80, the proof of R81 from two flags, and the examples from Krylov and Toeplitz families. R82 is derived here. Its parts are elementary, and no source was searched for them. Only two searches were made, both for papers already known by name, so the related work may be larger than what is cited. Lean: for a fixed schedule over a finite abelian group the count behind R80 is the theorem interface\_card; R81 and R82 have no Lean theorem.

**Tests of R83.** E52 enumerates it in 18 checks: 36 schedules of evaluations by characters on 12 abelian groups, from Z/6 and Z/8 to Z/4 × Z/2 × Z/3 and (Z/3)³, with 162 cuts and 126 steps; 144 pairs of submodules of (Z/N)^n for N = 4, 6, 8, 9 and 12 under 18 matrices Z, in 79 of which |D(A) ∩ D(B)| exceeds |D(A ∩ B)|; and uniform elements of S₃, S₄, A₄ and D₄ read on points, ordered pairs and 2-subsets, with 176 cuts and 128 steps.

**Status of R83.** The statement is Kareem Ibrahem's. Its ingredients are classical: the duality between the subgroups of a finite abelian group and those of its character group, and the order of the sum of two subgroups. No source was searched for the statement itself. The reading for Krylov sketches over Z/N and the comparison with groups that are not abelian are added here; for a uniform permutation the lift is the familiar law of sampling without replacement. Lean: the theorems overlap\_lift and interface\_card state the lift and the order of the interface through the kernels of the evaluations; the duality with the character group is not formalized.

## Addition of 15 December 2026: the source of list C and its formal proofs

List C of the AARD known values comes from the archive `statements_only.tar.gz`, which Levent Alpöge published on 7 December 2026: 41 Lean files, each with a statement and no proof. His announcement says that the results were obtained with a colleague, whom he does not name, and with heavy use of Claude. Item C32 is the file `SkolemProblem.lean`, and Hypothesis S, item C0, is part of it. The Report uses nothing else from list C, and this addition uses items C0 and C32 only.

**Formal proofs since.** On 12 December 2026 the proofs were sent to Andrew Sutherland as 15 Lean projects with 100,327 modules. His [verification page](https://math.mit.edu/~drew/alpoge-anon-claude/index.html), last updated on 14 December, reports that all 41 published statements are proved, that every proof depends only on Lean's three standard axioms, and that Lean's kernel accepts it. The page says that whether the statements say what is intended is a separate question. The identifiers in the posted proofs are machine-made strings, and no written account of the proofs was found on 15 December 2026. None of this was built or checked here.

**Hypothesis S.** `SkolemProblem.lean` was read again in full. Three of its seven parts are clauses (1) and (2) of Hypothesis S, with explicit computable functions θ and ψ, which the tab [Recent work and avenues](recent-work.md) writes out. A second Lean development, by [Baccetti and GPT-6.3 Astra](https://github.com/fcescob/skolem), states the hypothesis itself and derives it from OpenAI's manuscript on Vojta's conjecture. It was not checked here either. So A32(a) and (b), and the parts of R35 that use θ, no longer rest on a bare assumption: they rest on a statement that has a kernel-checked proof. They stay marked conditional, as the known values require for list C, because the proof was not checked here and no account of it that people can follow was found. The sentences of this Report that call Hypothesis S an assumption, or the Skolem problem open, describe the state before 12 December 2026.

**Other formal work of the same source.** The Riemann hypothesis and its form for Dirichlet L-functions were released as Lean on 20 November 2026, and the Lean FRO and the Mathlib Initiative [confirmed](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/) the proof of Mathlib's statement on 21 November. A finite-time singularity for the three-dimensional Euler equations, with Buckmaster and Coiculescu, is described as Lean formalized ([arXiv:2611.26772](https://arxiv.org/abs/2611.26772), not read in full). No result of this Report uses either.

**What this opens.** The tab [Recent work and avenues](recent-work.md) lists the publications found around this work and nine directions that the Report has not investigated. The nearest are an explicit form of R35, the rank of a window at every shift, the signs of windows, and a universal period sharper than ψ\*(N) of R48.

## Additions of 15 December 2026, second set: R84 to R91, the avenues of the recent work

The tab [Recent work and avenues](recent-work.md) lists nine directions that the Report had not taken up. This section takes up eight of them. All concern the windows of one integer matrix, as in R35 and R46 to R50. The ninth direction, from tensor geometry to recurrences, stays a reading task and is described at the end.

Three lists of the known values are used, and they keep their standing. List A supplies A29 to A32. List B and the papers cited below supply classical theorems, each marked where it was not read in full. List C supplies items C31, C32 and C40; every statement that uses one of them is marked conditional, and no proof of list C was built or checked for this section.

| Avenue | Result | Needs list C | Test |
| --- | --- | --- | --- |
| 1 | R84: R35 with the explicit bound θ, and a Lean file that derives Hypothesis S from C32 | Yes (C32) | Lean, compiled |
| 4 | R85: a period that depends on n alone, and the exact universal period up to order 6 | No | E53 |
| 2 | R86: ranks, simultaneous failure and every polynomial condition along the shifts | Only for the finite part (C32) | E54 |
| 3 | R87: the sign of the window sequence | Only for the general decision (C31, C32) | E55 |
| 5 | R88: how far residue certificates reach | No | E56 |
| 6 | R89: several multipliers | Only for effective bounds | E57 |
| 7 | R90: the number of dominant products | No | E55 |
| 8 | R91: pencils of subspaces | Not used; C40 was read in part | E58 |

**R84, the explicit form of R35 (conditional on item C32 of list C).** Let Δ\_W be the window sequence of R35, an integer recurrence of order N, the number of k-element subsets of {1, …, n}. Let M bound the absolute values of the coefficients of the characteristic polynomial of the k-th compound of Z and of Δ\_W(0), …, Δ\_W(N − 1). Item C32 gives Hypothesis S with the explicit functions θ(N, M) and ψ(N) written out in the tab [Recent work and avenues](recent-work.md). Let L be the period of R48 and R its set of whole failing classes. Then

```math
E(W)=\{\,m\le\theta(N,M):\ \Delta_W(m)=0\,\}\ \cup\ \{\,m>\theta(N,M):\ m\bmod L\in R\,\}.
```

- **The period of R48 serves.** L divides ψ\*(N), which divides ψ(N). A failing shift m beyond θ forces failure at every later shift of its class modulo ψ(N), by C32. These shifts lie in one class modulo L, and by R48 a class modulo L with infinitely many failing shifts fails entirely. So beyond θ the failing shifts are exactly the whole failing classes of R48.
- **Isolated failing shifts.** Every failing shift outside the whole classes is at most θ(N, M). This is the only place where C32 enters; the classes themselves need no hypothesis.
- **A32(b), explicit.** If Z is invertible, the seed is cyclic and no quotient of two products is a root of unity, every failing shift is at most θ(N, M).
- **The size of θ.** θ(N, M) exceeds a tower of six powers of 2 with 2N + N! + 440 on top. The certificate "check the windows up to θ" exists but cannot be run. The usable certificates remain those of R50 and R88.
- **Lean.** The file SkolemBridge of the Lean project copies the definitions of the three parts of C32 that are used and proves two things with the three standard axioms: the period function of C32 is primitive recursive, and the three parts give Hypothesis S, with θ and ψ as above. The three parts enter as a hypothesis. The file does not check C32.
- **Standing.** Conditional on list C. The addition of 15 December 2026 records what is known about the proofs of C32.

**R85, the universal period (no hypothesis).** For n ≥ 1 let 𝓡(n) be the set of integers r such that the group (Z/r)\* is a quotient of a subgroup of the symmetric group S\_n, and let W(n) be the least common multiple of 𝓡(n).

- **The bound.** Let χ be a monic integer polynomial of degree n with splitting field K, and w the number of roots of unity in K. The Galois group of K permutes the distinct nonzero roots of χ faithfully, and (Z/w)\* is its quotient that acts on the roots of unity. So w lies in 𝓡(n) and divides W(n). Hence the period L of R48 divides W(n) for every k and for every product of window sequences, and so does the modulus t of R86.
- **Values.** All subgroups of S\_2 to S\_6 were enumerated, 2, 6, 30, 156 and 1,455 of them. This gives W(2) = 12, W(3) = 12, W(4) = 120, W(5) = 2520 and W(6) = 5040. For these n, the set 𝓡(n) consists of the r for which the prime powers of the cyclic factors of (Z/r)\* sum to at most n. R48 had ψ\*(N) = 12, 2520, 720720 and 6,983,776,800 for N = 2 to 5.
- **Every n.** By a theorem of [Kovács and Praeger 1989](https://doi.org/10.2140/pjm.1989.136.283) (not read in full) an abelian quotient of a permutation group on n points has order at most 3^(n/3). So φ(w) ≤ 3^(n/3) for every n. Together with R48, the period L of a recurrence of order N divides the least common multiple of the r with φ(r) ≤ min(N(N − 1), 3^(N/3)). The second bound is the smaller one for N from 3 to 14.
- **Windows.** The bound depends on the size n of Z and not on the order N of the window sequence. For planes in dimension 4 the window sequences have order 6 and L divides W(4) = 120. The order alone would give W(6) = 5040, and R48 gave ψ\*(6) = 144,403,552,893,600.
- **Exact for orders up to 6.** The least ψ that satisfies clause (2) of Hypothesis S for every integer recurrence of order N is the least common multiple of the orders r of roots of unity that occur as a quotient of two roots of a monic integer polynomial of degree at most N. It is 12, 12, 120, 120 and 2520 for N = 2 to 6. Two orders allowed by the bound do not occur: no quotient has order 7, 9, 14 or 18 for N = 5, and none has order 16 for N = 6. The [Proofs tab](proofs.md) has the argument.
- **Witnesses.** Order 3 for x² + x + 1, order 4 for x² − 2x + 2, order 8 for x⁴ − 2x² + 2, order 5 for the fifth cyclotomic polynomial, orders 7 and 9 for the seventh and ninth.
- **Agreement.** The report of Subbarao named in the tab [Recent work and avenues](recent-work.md) states the same values for the orders 0 to 6. It is not reviewed and was read in part.
- **Open.** The exact value for N = 7 lies between 2520 and 720720. Whether 𝓡(n) is given by the sum of prime powers for every n was checked for n ≤ 6 only. R96 gives the value 2520 for N = 7, the least period for every order, and W(n) for every n.

**R86, everything algebraic along the shifts.** Let Z be an n × n matrix over Q and S any k × n matrix, for instance the Krylov sketch O\_k(Z, s). Let Γ be the multiplicative group generated by the nonzero eigenvalues of Z, and t the number of roots of unity in Γ. Let t₀ be the number of roots of unity in the subgroup generated by the quotients of two nonzero eigenvalues. Then t₀ divides t, t divides w, and w divides W(n) by R85.

- **Form.** Let P be a polynomial with rational coefficients in the entries of a k × n matrix. For m ≥ n the number P(S·Z^m) is a sum of p\_γ(m)·γ^m over monomials γ of degree at most deg P in the nonzero eigenvalues, with polynomials p\_γ.
- **Period.** The set of shifts m ≥ n with P(S·Z^m) = 0 is the union of whole classes modulo t and a finite set. For homogeneous P the modulus t₀ serves. For the rank of the window on a subspace of dimension k, the least common multiple of the periods L of R48 for the compounds 1 to k serves; it divides t₀.
- **Reason.** On a class modulo t, two monomials either have the same t-th power or t-th powers whose quotient is not a root of unity. So the sequence on the class has no quotient of characteristic roots that is a root of unity, and by the theorem of Skolem, Mahler and Lech it vanishes identically or finitely often.
- **The modulus cannot be lowered.** For a cyclic seed and each root of unity ζ in Γ there is a polynomial P with rational coefficients, on windows with one row, whose zero set is periodic with period exactly the order of ζ.
- **Rank profile.** The window on W has rank at least j at the shift m exactly when q\_j(m) ≠ 0, where q\_j(m) is the sum of the squares of the j × j minors of O\_k(Z, s·Z^m)·B\_W. The sequence q\_j is an integer recurrence of order at most H(n, j, 2), the number of vectors in {0, 1, 2}^n with sum 2j (R47). So each class has a generic rank, found from the first H(n, j, 2) terms of the class, and the rank falls below it at finitely many shifts.
- **Simultaneous failure.** The shifts at which every one of W\_1, …, W\_t fails are the zeros of the sum of the squares of their window sequences. They form whole classes, found by an identity test, and a finite set. This completes the row on simultaneous failure in Related work without any hypothesis, except for the finite set.
- **Patterns in time.** A condition on several consecutive windows, such as failure at m and at m + 1, is a polynomial condition on S·Z^m as well, so the same holds.
- **The finite part (conditional on item C32 of list C).** Each of these sequences is an integer recurrence, so by R84 its isolated zeros are at most θ of its order and its bound, and the profile, the simultaneous failures and the patterns are computable. Without C32 the finite part is computed when a certificate of R50 or R88 applies.
- **Related.** For general polynomial conditions along a linear orbit this is the setting of [Luca, Ouaknine and Worrell 2022](https://doi.org/10.1007/978-3-031-15839-1_1) (not read in full). What is added here is the modulus, the identity tests and the reading for windows.

**R87, the sign of the window sequence.** Let Z be diagonalizable with real entries, and write Δ\_W(m) as the sum of C\_d·ξ\_d^m over the distinct products ξ\_d of k eigenvalues. The dominant products of W are those of largest absolute value among the ξ\_d with C\_d ≠ 0. The sign of Δ\_W(m) is the orientation that the window gives to W.

- **One dominant product.** It is real, and from the shift m₀ of R50 on the sign of Δ\_W(m) is that of C·ξ^m. The orientation is constant from m₀ on when ξ > 0 and alternates when ξ < 0. For a cyclic seed and W in general position this is the case |λ\_k| > |λ\_(k+1)|, and ξ > 0 exactly when the number of negative eigenvalues among the k largest is even.
- **No positive dominant product.** If no dominant product is a positive real number, Δ\_W(m) is positive for infinitely many shifts and negative for infinitely many. The dominant part has mean zero and a positive mean square along the shifts, so it is below a negative constant infinitely often, and the rest is smaller by a geometric factor. By [Bell and Gerhold 2007](https://doi.org/10.1007/s11856-006-0015-1) (not read in full) both signs then occur with positive density. A conjugate pair λ\_k, λ\_(k+1) is the typical case.
- **A positive dominant product among several.** With dominant products ξ, η and the conjugate of η, where ξ > 0, the sign is constant from a shift on when |C\_ξ| > 2|C\_η| and both signs recur when |C\_ξ| < 2|C\_η| and η/ξ is not a root of unity. In general the question is the positivity problem for the sequence.
- **Decision (conditional on items C31 and C32 of list C).** For diagonalizable Z the sequence Δ\_W, from the shift 1 on, is a simple integer recurrence of order N′, the number of distinct nonzero products. By C32 it is decidable whether Δ\_W(m) ≥ 0 at every shift, and a finite check suffices: if Δ\_W(m) ≥ 0 up to the seven-fold iterated exponential of N′! + H + 490, then at every shift, where H bounds the coefficients and the first N′ terms. With the zero test of R84 this decides whether the orientation is the same at every shift. C31 states the same for recurrences that are not simple under conditions on each class; this was not worked out.
- **Without list C.** Positivity and ultimate positivity are decidable for integer recurrences of order at most 5 ([Ouaknine and Worrell 2013](https://doi.org/10.1137/1.9781611973402.27) (not read in full)), positivity for simple recurrences of order at most 9 ([Ouaknine and Worrell 2014a](https://doi.org/10.1007/978-3-662-43951-7_27) (not read in full)), and ultimate positivity for simple recurrences of every order ([Ouaknine and Worrell 2014b](https://doi.org/10.1007/978-3-662-43951-7_28) (not read in full)). The order of Δ\_W is the number of distinct products with nonzero coefficient (R50). So for diagonalizable Z it is decidable without list C whether the orientation of W is nonnegative from some shift on, and whether it is nonnegative at every shift when at most 9 products occur, for instance for planes in dimension 4.

**R88, the reach of the residue certificates (no hypothesis).** R50 certifies that no window fails when Δ\_W(m) has no zero residue in a full period of Z modulo a prime p.

- **Both directions.** Let p not divide det Z. The residues of Δ\_W modulo p are periodic over all integer shifts, the negative ones included, where Δ\_W(m) is a rational number whose denominator is a power of det Z. So a residue certificate proves that Δ\_W(m) ≠ 0 at every integer shift, and it can exist only then. An instance without failing shift m ≥ 0 but with a zero at a negative shift has no residue certificate for any modulus prime to det Z.
- **Several primes.** A shift m can fail only if m modulo the period of p is a zero residue, for every prime p used. The classes that survive modulo the least common multiple of the periods are sieved. When none is left, no window fails at any integer shift. This is a residue certificate modulo the product of the primes.
- **Counts.** Of 240 instances with cubic companion matrices, 44 have a failing shift up to 600. Of the other 196, 15 have a zero at a negative shift, the nearest between −16 and −1. For all of the remaining 181 a certificate exists: one prime up to 23 for 139, one prime up to 199 for 41 more, and two primes together for the last. Test E43 had found a prime up to 23 for 98 of its 136 instances. In the sample of E56 the instances that the primes up to 23 leave open are of two kinds: a zero at a negative shift, or a certificate at a larger prime.
- **In general.** That every recurrence without zero at any integer shift has a residue certificate is the Skolem conjecture, which is open. According to the abstract of [Lipton and others 2022](https://doi.org/10.1145/3531130.3533328) (not read in full), the Skolem problem is decidable for integer recurrences of order at most 7 whose extension to negative indices stays integral. For Z with determinant 1 or −1 the window sequence is of this kind. So for such Z it is decidable without hypothesis whether some window fails on W when at most 7 products occur, for instance for planes in dimension 4.
- **The reach of R49.** If χ is primitive modulo p, then det Z, the norm of a root, is a primitive root modulo p. So the criterion of R49 never applies beyond p = 3 when det Z is 1, −1 or a square. For twelve polynomials and the primes below 2000 the counts are those of a random generator of the field: 43 primes against 43.1 expected for x² + x + 2, 41 against 42.8 for x² + x + 3, and none above 3 for determinant 1, −1 and 4. The general test for roots of unity is the squarefree test of R50, which needs no primitivity and holds at every prime that does not divide one computable integer. No density statement is proved here.

**R89, several multipliers.** Let Z\_1, …, Z\_t be n × n matrices, S a k × n matrix and Δ(m) = det(S·Z\_1^(m\_1)⋯Z\_t^(m\_t)·B\_W) for exponents m = (m\_1, …, m\_t).

- **Form.** Δ(m) = ω\_S·A\_1^(m\_1)⋯A\_t^(m\_t)·ω\_W with A\_j the k-th compound of Z\_j. In each exponent Δ satisfies the recurrence of the characteristic polynomial of A\_j, of order N. This holds over every field, for multipliers that commute or not.
- **Box test.** Δ vanishes at every exponent exactly when it vanishes on the box of the exponents below N, which has N^t points.
- **Simplex test.** For commuting diagonalizable multipliers Δ(m) is the sum of c\_I·x\_I^m over the D distinct characters x\_I = (ξ\_(1,I), …, ξ\_(t,I)), the products of the joint eigenvalues. Distinct characters are linearly independent on the exponents with m\_1 + … + m\_t ≤ D − 1, so this simplex decides. A smaller simplex does not in general.
- **Every commuting family.** By R94 the exponents with m\_1 + … + m\_t ≤ d − 1 decide for all commuting multipliers, diagonalizable or not, where d ≤ N is the dimension of the reachable space.
- **Failure along a lattice direction.** With S = (1, 1), Z\_1 = diag(4, 1), Z\_2 = diag(1, 2) and W spanned by (1, −1), Δ(m) = 4^(m\_1) − 2^(m\_2) vanishes exactly on the line m\_2 = 2m\_1. Neither multiplier has a quotient of products that is a root of unity, and neither fails alone after the shift 0. A relation (ξ\_(1,I)/ξ\_(1,J))^(h\_1)⋯(ξ\_(t,I)/ξ\_(t,J))^(h\_t) = 1 between the multipliers takes the place of the roots of unity of R48.
- **Structure.** For commuting, diagonalizable and invertible multipliers in characteristic zero, by the theorem of [Laurent 1984](https://doi.org/10.1007/BF01388597) (not read in full) the failing exponents in Z^t form a finite union of cosets of subgroups, each subgroup defined by such relations. In particular they are finitely many when no relation with h ≠ 0 holds between two characters with nonzero coefficient. Whether a given coset fails entirely is an identity test, because Δ on a coset is a sequence of the same kind.
- **Repair.** For x⁴ − 2 and a line that fails on one class modulo 4, the windows with a second multiplier Z\_2 = Z\_1 + 1 fail at none of 600 pairs of exponents with m\_2 ≥ 1 in ten of twelve instances, and at 6 and 7 pairs in the other two.
- **Effective bounds.** The finite part is effective only through list C, by its effective form of the subspace theorem (item C18, whose file was not read). This was not worked out. For at most three characters the finite part is effective without list C (R98).

**R90, the number of dominant products (no hypothesis).** Let Z have distinct nonzero eigenvalues and the seed be cyclic.

- **Count.** By R50 the products with nonzero coefficient are the bases of the matroid of W in the eigenbasis. The dominant products are its bases of largest weight, for the weights log|λ\_i|. For W in general position, let a eigenvalues have the k-th largest absolute value, a\_1 of them among the k largest. Then there are C(a, a\_1) dominant products.
- **At most three.** For W in general position there are at most three dominant products exactly when a ≤ 3 or a\_1 = a: one for a gap, two for a pair of equal absolute value across the gap, three for a triple across it.
- **Consequence.** The classical effective results for recurrences with at most three dominant roots ([Mignotte, Shorey and Tijdeman 1984](https://doi.org/10.1515/crll.1984.349.63), [Vereshchagin 1985](https://doi.org/10.1007/BF01156238), neither read) then apply to Δ\_W on each class modulo L. This extends the case of one dominant product in R50 to these spectra. Four dominant roots, which occur for a = 4 with a\_1 = 1 or 3, are the subject of the preprint of Bilu listed in the Sources (not read in full). No explicit last failing shift is computed here; that needs explicit constants for linear forms in logarithms.
- **Signs.** R87 describes the orientation in the three cases.

**R91, pencils of subspaces.** Let W(t) be spanned by w\_1 + t·w\_1′, w\_2, …, w\_k, a line of subspaces through W(0).

- **One member for each shift.** The window sequence is linear in t: Δ(t, m) = a\_0(m) + t·a\_1(m), where a\_0 and a\_1 are the window sequences of W(0) and of the subspace with w\_1′ in the place of w\_1. At a shift with a\_1(m) ≠ 0 exactly one member fails, t(m) = −a\_0(m)/a\_1(m). This is the pencil rule of R30, applied to the window at each shift; what is new is the comparison between shifts.
- **Failing twice.** Two shifts share their failing member exactly when

```math
F(m_1,m_2)=a_0(m_1)\,a_1(m_2)-a_0(m_2)\,a_1(m_1)=0 .
```

- **Two exponents.** F is antisymmetric and is a sequence of the kind of R89 in two exponents, with the characters (ξ\_I, ξ\_J). So the box and simplex tests apply, and for invertible diagonalizable Z, by Laurent's theorem, the pairs of shifts with a common failing member form a finite union of cosets in Z². For a family of higher degree in t the resultant in t of Δ(t, m\_1) and Δ(t, m\_2) takes the place of F.
- **Counts.** In 35 random pencils with shifts up to 60 no member fails twice. In 19 pencils through a subspace made to fail at two chosen shifts, F finds the pair.
- **Item C40.** The Lean file of C40 was read in part. Its mixed part is stated for a class of data that, on a reading of the definitions that was not checked against all side conditions, contains the torus with its torsion cosets as special sets. Nothing is derived from C40 here.

**The ninth avenue.** According to its abstract, the draft of [Jian and He 2026](https://arxiv.org/abs/2612.20482) (not read in full) uses tensor geometry through one finite assertion that excludes a crossing rule; the rest of its argument is model theory and a count of primes. Nothing in the abstract bears on the cut ranks of R24 to R28 or on open question 7. The two sources were not read further.

**Tests of R84 to R91.** E53 enumerates the subgroups of S\_2 to S\_6 and their abelian quotients, confirms W(n), finds that the 10 subgroups of S\_5 with a quotient Z/6 are cyclic with orbits of sizes 3 and 2 and that the 45 subgroups of S\_6 with a quotient Z/4 × Z/2 are of one kind, and computes L for 1,517 polynomials of degree 2 to 6 and for 84 matrices of size 4 with k = 2; every L divides the exact value. E54 computes 152 rank profiles over shifts up to 260 for six matrices with t from 1 to 8: the rank never exceeds the value predicted for its class, 67 profiles differ between classes, 34 isolated exceptions lie at shifts up to 39, and for each matrix and each proper divisor d of t some profile is not periodic modulo d; in 72 families of three subspaces the common failing classes found by the identity test fail throughout, 23 families having one. E55 compares the sign of Δ\_W(m) with the sign of the dominant part at 51,657 decided shifts in 174 instances without a mismatch, and confirms the count C(a, a\_1) in 32 instances. E56 gives the counts of R88. E57 checks the recurrences for 24 pairs of multipliers, the box test including 12 cases that vanish identically, the simplex for 40 joint spectra, 12 instances of failure along a line and the 12 instances of the repair. E58 gives the counts of R91. All six end with every check passed.

**Status of R84 to R91.** Proved here without hypothesis: R85 except the bound for every n, the periodic parts of R86, the first three statements of R87, R88, the form and the tests of R89, the count of R90 and the reduction of R91. Conditional on list C: R84, the finite part of R86 and the decision in R87. Resting on a cited theorem that was not read in full: the bound 3^(n/3) in R85, the densities in R87, the structure statements of R89 and R91, the decidable cases quoted in R87 and R88, and the consequence in R90. The exclusions of R85 use the enumeration of E53. Lean: the conditional theorem for R84 is in the file SkolemBridge; the box test of R89, the two statements of R91 on one pencil, a residue certificate for the shifts m ≥ 0 (R88) and the sign at a dominant term (R87) are theorems of the files Words and Signs; R85, R86 and R90 have no Lean theorem. The [Proofs tab](proofs.md) has the arguments.

## Additions of 15 December 2026, third set: R92 to R95, three proposals

On 15 December 2026 Kareem Ibrahem proposed three statements: an exact law for the branches of a recursion that is affine in a shared parameter, a rational description of the principal failure component with the error term q^(−2) in the component rule, and a criterion for words in several multipliers. Each was checked, placed against the results that it extends, and sharpened where the proof gives more. All three hold. R93 settles open question 1. R95 was found while testing whether the length bound of R94 is attained.

No statement of list A or of list C is used in this section. List B enters once, as a pointer: the critical theorem of Crapo and Rota (B5) is a case of the count in R92. The cited papers supply the classical setting of R94 and one undecidability theorem; each is marked where it was not read in full.

| Proposal | Result | What the check gave | Test |
| --- | --- | --- | --- |
| Exact branch law | R92 | Holds for branches chosen by the values read; it is R76 on a path with a terminal read-out. A branch that only tests for zero needs an alternating sum | E59 |
| Incidence variety and the error term q^(−2) | R93 | Holds: the projection is birational with an explicit inverse, and the error of R40 is at most k⁴/q² | E60 |
| Words in several multipliers | R94 | Holds: d ≤ N words decide, and the simplex test of R89 extends to all commuting multipliers. Whether some word fails is undecidable | E61 |
| Added here | R95 | For a plane in dimension 4 the bound N − 1 is attained by one Krylov sequence exactly when the coefficient of t³ or of t in χ is zero | E61 |

**R92, the branch law for affine recursions (proposed by Kareem Ibrahem; R76 on a path).** Let θ be uniform on F\_q^d. A program keeps a state. At each step it reads the values of affine functions of the state and of θ, chooses a branch from the values read so far, and replaces the state by an affine function of the state and of θ that belongs to the branch. Along a path π the state is an affine function of θ, so π is the solution set of a system A\_π θ = b\_π, and a terminal quantity has the form y = B\_π θ + c\_π. Then

```math
\Pr[\pi]=\begin{cases}q^{-\operatorname{rank}A_\pi}&\text{if the system is consistent,}\\ 0&\text{otherwise,}\end{cases}
\qquad
H_q(y\mid\pi)=\operatorname{rank}\begin{pmatrix}A_\pi\\ B_\pi\end{pmatrix}-\operatorname{rank}A_\pi ,
```

and y is determined on π exactly when the row space of B\_π lies in the row space of A\_π. The two laws and the criterion are Kareem Ibrahem's. The rest is added here.

- **Where it stands.** This is R76 along a path. The row space U of A\_π is the span of the functionals read, the row space V of B\_π is what the terminal quantity reads, rank A\_π is the sum of the δ\_i along the path, and the entropy above is dim V − dim(U ∩ V), the δ of the terminal read-out. Affine functions and a state that depends on θ change nothing. Given the path, y is uniform on a coset of that dimension, which says more than its entropy.
- **All paths.** The paths that occur cut F\_q^d into affine subspaces. So the sum of q^(−rank A\_π) over them is 1, the entropy of the path to base q is the mean of rank A\_π, and the conditional entropy of y given the path is the mean of the entropy above. The terminal quantity is a function of the path exactly when the criterion holds on every path that occurs.
- **Zero tests.** The law needs branches chosen by the values read. A branch that asks only whether a value is zero, as a pivot test does, gives paths of the form A\_π θ = b\_π, ℓ\_j(θ) ≠ c\_j for j = 1, …, r, which are not affine subspaces. The probability of such a path is the alternating sum below, taken over the sets S for which the system A\_π θ = b\_π with ℓ\_j(θ) = c\_j for j in S is consistent.

```math
\Pr[\pi]=\sum_{S\subseteq\{1,\dots,r\}}(-1)^{|S|}\,q^{-\operatorname{rank}(A_\pi;\,\ell_S)}
```

- **Bounds under zero tests.** Let the path occur, and let r′ of its tests be not constant on the affine space A\_π θ = b\_π. Then q^(−rank A\_π)·(1 − r′/q) ≤ Pr\[π\] ≤ q^(−rank A\_π).
- **The terminal quantity under zero tests.** On such a path y is in general not uniform on its values. Its law is within r′/q in total variation of the uniform law on a coset of the dimension above, and its entropy is at most that dimension. For r′ ≤ q − 2 it is determined on the path exactly when the criterion holds. For r′ ≥ q − 1 the criterion can fail: over F₂ the test ℓ ≠ 0 is the equation ℓ = 1.
- **List B.** For tests through one point and no equation the alternating sum counts the points off a central arrangement of hyperplanes. That is the count of the critical theorem of Crapo and Rota (B5) for one functional.
- **Checks.** Test E59 enumerates every θ. For 84 programs with branches chosen by the value read, over F₂, F₃, F₅ and F₇, all 3,733 paths that occur have the stated probability, the terminal quantity is uniform on a coset of the stated dimension, and it is determined on 1,420 paths, exactly those that meet the criterion. For 84 programs with zero tests, over F₂ to F₁₁, the alternating sum is exact on all 1,409 paths. On 326 of them the terminal quantity is not uniform, and the largest distance from the uniform law is 0.75. The criterion is exact on the 747 paths with r′ ≤ q − 2 and fails on 39 paths with more tests.

**R93, the principal component is rational, and the component rule to the order q^(−2) (proposed by Kareem Ibrahem; sharpens R40 and settles open question 1).** Let Z be nonderogatory over F\_q, and let W have dimension k and not be invariant under Z. Call a point \[x\] of the projective space P(W) *full* when x, Zx, …, Z^(k−1)x are independent. The incidence variety consists of the pairs (\[x\], s) of a full point and a seed s with O\_k(Z, s)x = 0. The closure of its image in the space of seeds is the principal component M of R40. The projection of the incidence variety to M is birational, and

```math
\Bigl|\Pr[\text{fail on }W]-\frac{1+e}{q}\Bigr|\ \le\ \frac{k^{4}}{q^{2}}
```

for every q, with e as in R40: the number of eigenvalues of Z in F\_q whose eigenvector lies in W. The incidence variety, its dimension (k − 1) + (n − k) = n − 1, its rationality, the birational projection and the error term of order q^(−2) were proposed by Kareem Ibrahem. The proof, the inverse map, the constant and the statements below are added here.

- **Why the projection is birational.** The incidence variety is a vector bundle of rank n − k over the open set of the full points, so it is irreducible and rational of dimension n − 1. By R40 its image has the same dimension, so a general fibre is finite. A fibre is the set of the full points in the projective space of a kernel, an open subset of a projective space, so a general fibre is one point. Where O\_k(Z, s)B\_W has rank k − 1, every nonzero column of its adjugate gives the kernel point; this is the inverse map. Hence M is a rational variety.
- **Smooth points.** Let the kernel of O\_k(Z, s) on W be the line of x, and let y span the left kernel of O\_k(Z, s)B\_W, read as a polynomial of degree below k. Then the gradient of f\_W at s is a nonzero multiple of y(Z)x. It is not zero when x is full, and it is zero when the kernel has dimension 2 or more. So a seed whose kernel is one full point is a smooth point of the failure hypersurface, and M has multiplicity one in f\_W.
- **The failure form factorizes.** Let W₀ be the largest invariant subspace of W, of dimension k₀ < k and with minimal polynomial c₀, and put W′ = c₀(Z)W. Then f\_W is a constant times the product of the failure form of W₀ and the failure form of the sketch with k − k₀ rows on W′. The first factor is the norm form of F\_q\[t\]/(c₀): over the algebraic closure it is the product of the linear forms of the hyperplanes of R40, one for each root of c₀ with its multiplicity. The second factor is absolutely irreducible and defines M. So M has degree exactly k − k₀, where R40 had the bound k − e.
- **The count.** Let m be the number of full points over F\_q, B the set of the seeds whose kernel contains a point that is not full, and T the number of pairs of a full point and a seed through it whose kernel has dimension 2 or more. The number of failing seeds lies between the two bounds below.

```math
m\,q^{\,n-k}+\#B-T\ \le\ \#\{\text{failing seeds}\}\ \le\ m\,q^{\,n-k}+\#B
```

- **The three terms.** For q > k the number m lies between (q^k − k·q^(k−1))/(q − 1) and (q^k − 1)/(q − 1), the size of B lies between e·q^(n−1) − C(e, 2)·q^(n−2) and e·q^(n−1) + k²(k − 1)²·q^(n−2), and T is at most (k² + k)·q^(n−2). For q ≤ k the bound k⁴/q² holds trivially. The main term q^(n−1) of M is the number of points of the bundle. No estimate of Lang–Weil type is used, and the term of order q^(n−3/2) of R40 does not occur. The constant k⁴ was not optimized.
- **Invariant W.** Then only the hyperplanes occur, and the number of failing seeds differs from e·q^(n−1) by at most k²·q^(n−2).
- **What stays open.** The coefficient of q^(n−2) depends on the position of W: in test E60 it lies between −2.93 and 2.72. When every point of P(W) is full and no seed has a kernel of dimension 2, the number of failing seeds is exactly q^(n−k)(q^k − 1)/(q − 1), the case of equality in R3.
- **Checks.** Test E60 enumerates every seed with its kernel in 148 instances over the prime fields F₂ to F₁₃, with n from 4 to 9 and k from 2 to 4: random W, W through one or two eigenvectors, through a Jordan chain, through an invariant plane without eigenvector, W inside an invariant subspace of dimension k + 1, W spanned by sums of two eigenvectors, and invariant W. The two bounds of the count, the factorization at every seed and every bound of the proof hold. At 34,385 seeds whose kernel is one full point the gradient is a nonzero multiple of y(Z)x, and a column of the adjugate is the kernel point.

**R94, words in several multipliers (proposed by Kareem Ibrahem; extends R89).** Let Z\_1, …, Z\_t be n × n matrices over a field, S a k × n matrix and W a subspace of dimension k. For a word w = i\_1 i\_2 ⋯ i\_r put Z\_w = Z\_(i\_1)⋯Z\_(i\_r) and Δ(w) = det(S·Z\_w·B\_W) = u·A\_(i\_1)⋯A\_(i\_r)·v, with A\_i the k-th compound of Z\_i, v = ω\_W, u = ω\_S and N the number of k-element subsets of {1, …, n}, as in R89. Let L\_j be the span of the vectors A\_w·v over the words of length at most j, and L\_∞ their union, of dimension d. Then

```math
\Delta(w)=0\ \text{for every word }w\iff u\cdot L_\infty=0,\qquad L_\infty=L_{d-1},\qquad d\le N .
```

So if some word preserves W, a word of length at most d − 1 ≤ N − 1 does. The reachable spaces, the criterion and the bound N − 1 are Kareem Ibrahem's. The rest is added here.

- **Basis words.** A search by length finds d words whose vectors A\_w·v form a basis of L\_∞, each a letter put in front of an earlier one, with at most t·d products of a matrix and a vector. Δ vanishes on every word exactly when it vanishes on these d words. They depend on the multipliers and on W, not on S.
- **Commuting multipliers.** If the multipliers commute, every word is a sorted word, so Δ(m) of R89 vanishes at every exponent exactly when it vanishes for m\_1 + … + m\_t ≤ d − 1. This is the simplex test of R89 without the hypothesis that the multipliers are diagonalizable. For diagonalizable ones d is at most the number D of characters of R89. The hypothesis was needed for D: with Z of rows (1, 1) and (0, 1), S = (1, 0) and W spanned by the second basis vector, Δ(m) = m, there is one character, and the shift 0 alone does not decide.
- **Multipliers that do not commute.** The box test of R89 concerns the sorted words only. The criterion concerns all words.
- **Two instances.** Two instances with t multipliers define the same function of w exactly when they agree on the words of length below the dimension of the reachable space of their direct sum, which is at most N + N′. The function Δ depends only on the pairing of L\_∞ with the span of the rows u·A\_w. The rank r of that pairing is the rank of the matrix (Δ(w w′)) over all pairs of words, and it is the least dimension of a representation of Δ by matrices.
- **The length N − 1 is attained.** For k = 1 one nilpotent block of size n, with W the last coordinate line and S the first coordinate, has Δ ≠ 0 at the length n − 1 only. For n = 4 and k = 2 one multiplier with a Krylov sketch attains it (R95). For maps of the coordinates and coordinate subspaces the length N − 1 is attained for n = 4 and for n = 5 with k = 2, by two maps. Whether it is attained for every n and k is open.
- **Whether some word fails is undecidable.** The criterion decides whether every word fails. For k = 1, with S and W coordinate lines, Δ(w) is one entry of Z\_w. By the abstract of [Cassaigne, Halava, Harju and Nicolas 2014](https://arxiv.org/abs/1404.0644) (not read in full), it is undecidable whether some product of given integer matrices has a zero in the upper left corner, for five matrices of size 3 and for two of size 9, and in the upper right corner, for six matrices of size 3. So for integer multipliers no procedure decides whether some word fails, already for k = 1 and n = 3. For one multiplier this question is the Skolem problem of R35 and R84. A statement like R84 for words in several multipliers therefore cannot hold in general.
- **Prior work.** For functions on words defined by matrices the criterion is classical. Linear representations of such functions are usually traced to [Schützenberger 1961](https://doi.org/10.1016/S0019-9958%2861%2980020-X) (not read in full). By its abstract, [Tzeng 1992](https://doi.org/10.1137/0221017) (not read in full) decides the equivalence of two probabilistic automata with n\_1 and n\_2 states in time O((n\_1 + n\_2)⁴). What is added here is the reading for sketches: compounds and Plücker vectors, the simplex test, the extremal examples and the link to the Skolem problem.
- **Checks.** Test E61 draws 64 instances with two or three multipliers over the field with 10,007 elements, n from 3 to 6 and k from 1 to 3. The dimensions of the L\_j increase strictly and stop within d − 1 steps, d basis words are found with at most t·d products, and the determinant agrees with the compounds on 384 words. Δ vanishes on the basis words exactly when it vanishes on every word of length up to 10 for two multipliers and up to 6 for three; 28 instances vanish identically. The shortest word with Δ ≠ 0 found by that enumeration is the first level that u meets. For 42 pairs of commuting multipliers, 36 of them with repeated eigenvalues, the simplex and the box of exponents up to N agree; 14 planted pairs vanish identically. For 32 pairs of instances the test of equality agrees with the comparison on all words of length up to 5, and the matrix (Δ(w w′)) on the basis words equals the pairing computed from the compounds. All 32,896 pairs of maps of four coordinates were searched: the longest shortest word between coordinate planes has length 5. Among 60,000 random pairs and triples of maps of five coordinates the longest has length 9.

**R95, the latest first preserving window of a plane in dimension 4 (added here; the range of R46 and the bound of R94 are attained by one Krylov sequence).** Let Z be a 4 × 4 matrix over a field whose six products of two eigenvalues are distinct, s a seed, and Δ\_W(m) = det(O\_2(Z, sZ^m)·B\_W) the window sequence of a plane W, so that N = 6. By R46 a plane that some window preserves is preserved by a window of shift at most 5. A plane whose first preserving window has the shift 5 exists exactly when s is cyclic and the coefficient of t³ or the coefficient of t in χ is zero. That plane is then unique. In every other case each plane that some window preserves is preserved by a window of shift at most 4.

- **Why.** In a basis of eigenvectors Δ\_W(m) is the sum of s\_i·s\_j·(z\_j − z\_i)·v\_ij·(z\_i z\_j)^m over the pairs i < j, with v the Plücker vector of W. Vanishing at the shifts 0 to 4 fixes the six coefficients up to a factor, so it fixes v. That v is the Plücker vector of a plane exactly when it satisfies the Plücker relation, and by an identity of rational functions, checked by computer algebra, the relation holds exactly when the product of the two coefficients is zero.
- **Example.** Z = diag(1, 2, 3, −6) has trace 0. With the seed (1, 1, 1, 1) the plane spanned by (243, 0, −35, 2) and (0, 243, −128, 5) fails at the shifts 0 to 4 and is preserved at the shift 5.
- **Checks.** Test E61 confirms the identity by computer algebra and at 2,976 integer spectra, builds the plane in 40 of them, and enumerates every plane for 18 diagonal matrices over F₁₁ and F₁₃, six of each kind: the largest first preserving shift is 5, for one plane, exactly when one of the two coefficients vanishes, and 4 otherwise.

**Status of R92 to R95.** All four are proved here without hypothesis, and none uses list A or list C. The two laws of R92 are R76 on a path; the statements on zero tests are added. R93 takes the irreducibility and the dimension of M from R40 and replaces its count of points, so the component rule no longer rests on the estimate of Cafure and Matera. The criterion of R94 is classical for functions on words, and its undecidability statement is quoted from an abstract. R95 rests on one identity of rational functions that was verified by computer algebra and not by hand. Lean theorems state the two laws and the criterion of R92 for a path given as a linear system and, for the function u·A\_w·v, the criterion and the length bounds of R94; no Lean theorem covers R93 or R95. No search of the literature was made for the four results beyond the works cited. The [Proofs tab](proofs.md) has the arguments.

## Additions of 15 December 2026, fourth set: R96 to R101, extensions and a second literature review

On 15 December 2026 Kareem Ibrahem asked for three things: to explore the example with pure powers in R89, to look for extensions that the new examples make possible when they are applied to the older theorems, and to search the literature again for equivalent theorems, for answers to the open questions and for ways around the restrictions. This section holds the six results that came out of it. The review itself is in the tab [Recent work and avenues](recent-work.md). R96 settles open question 13. R97 proves the proposal of 13 December 2026 that open question 2 records. R101 answers open question 12 over a fixed finite field.

No statement of list C is used in this section. List A enters only through R40, R41, R48, R85 and R93, which are used as proved. List B supplies no step. The cited papers supply classical theorems, each marked where it was not read in full. Beal's conjecture is quoted in R98 as a statement. OpenAI released a Lean proof of it on 14 December 2026, which was not built or checked here, so the one sentence that uses it is marked.

| Result | Extends | What it gives | Test |
| --- | --- | --- | --- |
| R96 | R85, R48, R86 | Two roots of a rational polynomial of degree N with a quotient of order r: every prime power p^j that exactly divides r has φ(p^j) ≤ N. The universal period for every order, and W(n) for every n | E62 |
| R97 | R41, R93 | For q ≥ 3 every seed can fail on a subspace only when its dimension is at least q + 2 | E63 |
| R98 | R89, R94 | Windows with pure powers are exponential Diophantine equations; what is known about them, read for windows | E64 |
| R99 | R46, R87, R90 | For real products the failing shifts are at most the sign changes of the coefficients | E64 |
| R100 | R83 | The overlap of two evaluations over Z/p^k from the invariant factors | E65 |
| R101 | R82 | A bounded interface forces a bounded distance to a full family over a fixed finite field | E65 |

**R96, roots of unity as quotients of two roots, and the universal period for every order (added here; settles open question 13).** Let f be a polynomial of degree N with rational coefficients and f(0) ≠ 0. Let two of its roots have a quotient that is a root of unity of order r. Then

```math
\varphi(p^{j})\le N\qquad\text{for every prime power }p^{j}\text{ that exactly divides }r .
```

- **The universal period.** Let L(N) be the least common multiple of the integers m with φ(m) ≤ N. For every N ≥ 2 the least ψ that satisfies clause (2) of Hypothesis S for every integer recurrence of order N is L(N). It is 12, 12, 120, 120, 2520, 2520, 5040, 5040, 55440, 55440 and 720720 for N = 2 to 12. For N = 7 the value is 2520, where R85 had only the bounds 2520 and 720720.
- **Sharp.** For a prime power m ≥ 3 the polynomial Φ\_m(x − 1) has degree φ(m), and its roots 1 + ζ and 1 + 1/ζ have the quotient ζ of order m. Equality also occurs for roots that are not conjugate: 1 + i and √2 have a quotient of order 8, and their two minimal polynomials have 4 = φ(8) roots together.
- **Only prime powers.** The bound φ(r) ≤ N is false for roots that are not conjugate. The product of the third and the fifth cyclotomic polynomial has degree 6 and two roots with a quotient of order 15, and φ(15) = 8.
- **How it is proved.** The r′-th powers of the roots of f are the roots of a rational polynomial of degree N, so r may be taken to be p^j. The roots that differ from one root by a p-power root of unity form a class. The Galois group permutes g classes of that size, and the stabilizer of the class acts on it by affine maps x ↦ ax + b of the exponents modulo a power of p. The multipliers a form a group of at least φ(p^J)/g elements, where p^J is the number of p-power roots of unity in the splitting field. Three statements on groups of affine maps of Z/p^j then bound the class from below. For p = 2 the statement needed is weaker than for odd p, and the weaker one is exact: the group generated by x ↦ 3x + 4 and x ↦ 5x + 4 on Z/8 has four multipliers and two orbits of two points, which is the example 1 + i and √2.
- **W(n) for every n.** A prime power p^j lies in the set 𝓡(n) of R85 in exactly these cases: p is odd and the prime powers in the factorization of φ(p^j) sum to at most n; p^j = 2; p^j = 4 and n ≥ 2; p = 2, j ≥ 3 and n ≥ 2^(j−2) + 2. Since W(n) is the least common multiple of the prime powers in 𝓡(n), it is known for every n: 720720 for n = 7 and n = 8, and 3,603,600 for n = 9. Each of these prime powers occurs as a divisor of the number of roots of unity in the splitting field of a polynomial of degree n, so W(n) is the least bound of its kind. The case p = 2 rests on a statement proved in the [Proofs tab](proofs.md): a transitive 2-group of degree 2^a has no quotient that is the product of a cyclic group of order 2^a and a group of order 2.
- **The set 𝓡(n) itself.** Whether every r in 𝓡(n) is described by the sum of the prime powers of the cyclic factors of (Z/r)\* is a case of a conjecture on permutation groups: an abelian quotient of a group of permutations of n points should itself be a group of permutations of n points. [Kovács and Praeger 2000](https://doi.org/10.1017/s0004972700018797) (not read in full) call it unproved, and the introduction of [arXiv:2102.01463](https://arxiv.org/abs/2102.01463) (not read in full) says that it remains open. Neither W(n) nor L(N) depends on it.
- **Windows.** For windows with one row, and with n − 1 rows, the period L of R48 divides L(n). This is smaller than W(n) from n = 5 on: 120 against 2520 for n = 5, and 2520 against 5040 for n = 6. For k rows in general L divides both W(n) and L(N), with N the number of k-element subsets. The least period that serves every window with 2 ≤ k ≤ n − 2 is not determined here.
- **Prior work.** For two conjugate roots the stronger bound φ(r) ≤ deg f is known; the introduction of [Drungilas and Dubickas 2004](https://doi.org/10.1017/s0013091503000427) (not read in full) reports it. [Dubickas 2012](https://doi.org/10.1017/S1446788712000183) (not read in full) bounds, for one polynomial of degree d, the least T such that no two distinct T-th powers of roots have a root of unity as quotient: log T is below (2 + ε)·√(d log d) for large d. The least common multiple over all polynomials of one degree, which is the number needed here, is a different quantity. The report of Subbarao named in the tab [Recent work and avenues](recent-work.md) states it as open from degree 7 on. No statement of the bound for roots that are not conjugate was found.

**R97, every seed fails only on subspaces of dimension at least q + 2 (added here; sharpens R41 for q ≥ 3).** Let q ≥ 3, let Z be nonderogatory over F\_q, and let W have dimension q + 1. Then some seed preserves W. With R41, every seed can fail on a subspace of dimension k only when q + 2 ≤ k ≤ n − 2, so only when n ≥ q + 4. This is the statement proposed on 13 December 2026 whose case of rank four or more open question 2 left unsettled.

- **Step 1, the form.** If every seed fails, the failure form f\_W of degree q + 1 vanishes at every point of F\_q^n. A form of that degree with that property is a combination of the binomials x\_i^q x\_j − x\_i x\_j^q, that is x^(q)·A·x for an alternating matrix A, where x^(q) is the vector of the q-th powers.
- **Step 2, the rank of A is 2 or 4.** The gradient of x^(q)·A·x vanishes exactly on the kernel of A, a linear space of dimension n − rank A. By R93 the gradient of f\_W vanishes at every seed whose kernel on W has dimension 2 or more. Those seeds form the set where a k × k matrix of linear forms has rank at most k − 2, and every part of such a set has dimension at least n − 4. So rank A ≤ 4, and an alternating matrix has even rank.
- **Step 3, rank 2.** Then f\_W is the product of the q + 1 linear forms of a pencil that are defined over F\_q. By the factorization of R93, all but one of them are the forms s ↦ s·v of q eigenvectors v in W with distinct eigenvalues in F\_q. These q forms are independent, and a pencil holds only two independent forms. So q ≤ 2.
- **Step 4, rank 4.** Then the failure hypersurface is a cone over a smooth surface of degree q + 1 in projective 3-space. Such a surface has C(q, 3) independent regular 2-forms, a positive number for q ≥ 3, and so has every product of it with a projective space. A rational variety has none. But f\_W is then irreducible, so the hypersurface is the principal component M, which is rational by R93.
- **Over F₂ with k = 3.** The same steps leave rank 2 and rank 4. Rank 2 occurs exactly when t²(t + 1)² divides χ, and then for exactly one subspace: in the ring F₂\[t\]/(χ) of R7 it is spanned by χ/t, χ/(t + 1) and χ/(t²(t + 1)²), and the failure form is h(0)·h(1)·(h(0) + h(1)). Rank 4 was not found for n ≤ 7 and is not excluded by the proof.
- **What stays open.** Whether every seed can fail on some subspace when q ≥ 3. The forms of degree q + 2 or more that vanish at every point have no normal form of this kind, so the proof does not extend as it stands.
- **Literature.** The forms of step 1 are classical: hypersurfaces of degree q + 1 through every point were studied by Tallini in 1961, according to [Homma and Kim 2013](https://doi.org/10.1016/j.laa.2012.08.032) (not read in full), and the alternating matrix appears in [Tironi 2017](https://doi.org/10.1016/j.ffa.2017.06.015) (not read in full). Hypersurfaces x^(q)·A·x = 0 are studied as q-bic hypersurfaces by [Cheng 2025](https://doi.org/10.4310/PAMQ.250402030943) (not read in full). No statement about Krylov sketches was found in these works.

**R98, windows with pure powers (the example of R89, read against the literature).** In the example of R89 take Z\_1 = diag(a, 1, 1), Z\_2 = diag(1, b, 1), Z\_3 = diag(1, 1, c), S = (1, 1, 1) and W spanned by (1, 1, −1). Then Δ(m) = a^(m\_1) + b^(m\_2) − c^(m\_3), and the failing exponents are the solutions of a^x + b^y = c^z. Let a, b and c be integers above 1 without common prime factor.

- **Finite, and decided by a small simplex.** Each of the three terms is nonzero, so no proper part of the sum can vanish, and the two quotients a^(m\_1)/c^(m\_3) and b^(m\_2)/c^(m\_3) determine the exponents, because the bases have no common prime factor. So the failing exponents are finitely many, by the finiteness of the solutions without vanishing part of a linear equation in a group of finite rank, quoted below. The sufficient condition of R89 does not apply as it stands, because two characters agree in one coordinate. By R94 the exponents with m\_1 + m\_2 + m\_3 ≤ 2 decide whether Δ vanishes identically.
- **At most two.** According to the abstract of [Miyazaki and Pink 2024](https://doi.org/10.1353/ajm.2024.a923236) (not read in full), the equation has at most two solutions in positive integers, except in one case, which has exactly three. In test E64 the bases 3 and 5 with c = 2 have three, from 3 + 5 = 2³, 3³ + 5 = 2⁵ and 3 + 5³ = 2⁷, and no other triple of bases up to 30 has more than two.
- **Two multipliers.** With Z\_1 and Z\_2 alone and W spanned by (1, −1, −c), Δ(m) = a^(m\_1) − b^(m\_2) − c. By [Bennett 2001](https://doi.org/10.4153/cjm-2001-036-6) (not read in full; the abstract was read) at most two pairs of positive exponents fail. For c = 1 and exponents above 1 the only failure over all bases is 3² − 2³ − 1, by the theorem of [Mihăilescu 2004](https://doi.org/10.1515/crll.2004.048) (not read).
- **One multiplier.** For Z = diag(a, b, c) the window sequence is a^m + b^m − c^m. By R99 it fails at most once when c is the largest or the smallest of the three, and by the theorem of [Wiles 1995](https://doi.org/10.2307/2118559) (not read) never for |m| ≥ 3.
- **Assuming Beal's conjecture.** No exponent vector with m\_1, m\_2, m\_3 ≥ 3 fails. This sentence is the statement of the conjecture for the bases a, b, c. It is marked because the Lean proof that OpenAI released on 14 December 2026 was not built or checked here and no check by others was found. In the box of test E64 no such vector exists.
- **Effective for three characters.** A window with three characters leads to an equation with two unknowns in a finitely generated group. For such equations explicit bounds for the solutions are known through linear forms in logarithms ([Győry and Yu 2006](https://doi.org/10.4064/aa123-1-2), not read). So the finite part of R89 is effective, without list C, whenever at most three characters have a nonzero coefficient. For four or more characters the finiteness comes from the subspace theorem and no bound for the solutions is known; that case stays as in R89.
- **Uniform counts.** By the abstract of [Evertse, Schlickewei and Schmidt 2002](https://doi.org/10.2307/3062133) (not read in full), the number of solutions of a linear equation in a multiplicative group of finite rank, with no vanishing proper subsum, has a bound that depends only on the number of terms and on the rank. For windows: the failing exponent vectors at which no proper part of the sum vanishes give a bounded number of values of the quotients of the terms, and when these quotients determine the exponents, as in the example, the number of such vectors is bounded by a function of the number of characters and the number of multipliers alone.
- **Residues.** The method of [Bertók and Hajdu 2016](https://doi.org/10.1090/mcom/3002) (not read in full; the abstract was read) solves such equations by residues modulo well-chosen numbers and rests on a conjecture of the kind of Skolem's. It is the method of the residue certificates of R88 for several exponents.

**R99, the number of failing shifts for a real spectrum (added here; the rule of signs of Laguerre applied to R50).** Let Z be invertible and diagonalizable with real eigenvalues, and write Δ\_W(m) as the sum of C\_d·ξ\_d^m over the D distinct products ξ\_d with C\_d ≠ 0, as in R87.

- **Positive products.** If every ξ\_d is positive, the number of failing shifts, over all integers m, is at most the number V of sign changes in the sequence of the C\_d ordered by ξ\_d. In particular it is at most D − 1.
- **Products of both signs.** On the even shifts and on the odd shifts Δ\_W is a sum of this kind in the squares ξ\_d². So a parity class fails entirely exactly when its combined coefficients vanish, which is the case −1 of R48, and otherwise it holds at most as many failing shifts as its combined coefficients change sign. There are at most 2(D − 1) isolated failing shifts.
- **Sharp for one row.** For k = 1 and distinct positive eigenvalues, any n − 1 shifts can be made the failing shifts of some W, and then no other shift fails.
- **With R46.** An instance with positive products that fails at D − 1 consecutive shifts never fails at any other shift, before or after. With R95: for a plane in dimension 4 with positive eigenvalues the first preserving shift is at most 4, when its six products are distinct, since neither of the two coefficients of R95 vanishes.
- **Complex spectra.** There the count is the zero multiplicity of a recurrence. A bound that depends on the order alone is due to [Schmidt 1999](https://doi.org/10.1007/BF02392575) (not read), and by its abstract [Amoroso and Viada 2011](https://doi.org/10.4064/aa147-4-4) (not read in full) improve the count of the progressions by one exponential. These bounds are far above D − 1.
- **The rule.** A real sum of D exponentials c\_i·ξ\_i^x with distinct positive ξ\_i has at most as many real zeros, counted with multiplicity, as the c\_i, ordered by ξ\_i, change sign. It is Laguerre's extension of the rule of Descartes ([Jameson 2006](https://doi.org/10.1017/s0025557200179628), not read in full) and is proved again in the [Proofs tab](proofs.md).

**R100, the overlap law over Z/p^k from invariant factors (R83 made explicit).** Let the parameter θ be uniform on (Z/p^k)^d and let two evaluations be θ ↦ Aθ and θ ↦ Bθ for matrices A and B. For a matrix M let e\_1 ≤ e\_2 ≤ … be the exponents of p in its invariant factors, and λ(M) the sum of the numbers k − e\_i that are positive. Then the evaluation by M has p^λ(M) values, and the lift of R83 is

```math
L=|U\cap V|=p^{\,\lambda(A)+\lambda(B)-\lambda\binom{A}{B}} .
```

- **Two rows.** For two rows u and v, each with an entry prime to p, L = p^min(k, μ), where μ is the least exponent of p in a 2 × 2 minor of the two rows. Rows that are independent modulo p have L = 1, and rows that agree up to a unit modulo p^μ and not modulo p^(μ+1) have L = p^μ.
- **Reading.** Over a field the overlap is a dimension. Over Z/p^k it is graded by the valuations of the minors, and the half symbol of R83 (read s, then 2s over Z/4) is the case μ = 1.
- **A parallel.** Lemma 2.2 of OpenAI's manuscript *Simultaneous adelic comparison and arithmetic tensor geometry* of 14 December 2026 (read in part) describes the change of its pivot sums under an exchange by the valuations of 2 × 2 minors. Nothing from that manuscript is used here.

**R101, a bounded interface forces a bounded distance over a fixed finite field (partial answer to open question 12; rests on two cited theorems).** Let M be a linear family over F\_q whose inputs have dimension n ≥ 2, c its largest overlap and d its distance to the nearest full family, as in R82. Then d is at most a number that depends only on q and c.

- **Step 1, projections.** Let K be the annihilator of M in the space X ⊗ U of the pairs of an input and a functional of the outputs. The full families correspond to the subspaces X ⊗ U\_1, which are the subspaces invariant under every linear map g of X. For a projection P with image A and kernel B, the defect dim(PK + K) − dim K is the overlap ω(A, B). So every projection has defect at most c.
- **Step 2, all maps.** Every square matrix over a field is a linear combination of three idempotent matrices ([de Seguins Pazzis 2010](https://doi.org/10.1016/j.laa.2010.04.017), not read in full; the abstract and the main theorem were read). So every g has defect at most 3c. The factor 3 occurs in test E65.
- **Step 3, a subgroup close to its conjugates.** For invertible g the subspaces K and gK meet in a subgroup of index at most q^(3c) in each. By the abstract of [Bergman and Lenstra 1989](https://doi.org/10.1016/0021-8693%2889%2990275-5) (not read in full), a subgroup whose intersections with its conjugates have index at most m is commensurable with a normal subgroup, with indices bounded in terms of m alone. Applied to K inside the group of the maps v ↦ gv + w, this gives a subgroup of X ⊗ U that every g preserves and whose distance to K is bounded in terms of q^(3c). It is closed under the scalars, so it is a subspace X ⊗ U\_1.
- **What stays open.** A bound that does not depend on q. In the families of R82 and of test E65 the distance is at most 3 for c = 1 and at most 4 for c ≤ 3. [Ben Yaacov and Wagner 2020](https://doi.org/10.1017/jsl.2020.29) (not read in full) treat families of subspaces in a model-theoretic setting; no explicit bound was found in the part read.

**Tests of R96 to R101.** E62 checks the three statements on affine maps behind R96 on all 458 subgroups of the affine groups of Z/m for the ten prime powers m up to 16 and on 793 sampled subgroups for m = 25, 27, 32, 49 and 64; the statement for odd p fails for p = 2 at 136 pairs of orbits, and the weaker one holds with equality there. Of the 23 subgroups of the Sylow 2-subgroup of S₈ that contain a cycle of length 8, none has a quotient of exponent 8 and rank 2. In 40 cyclotomic and Kummer fields, 4,237 pairs of numbers with a quotient of exact order r were computed exactly, 3,207 of them not conjugate; the bound holds in all, with equality in 268. E63 confirms step 1 of R97 by linear algebra for ten pairs of q and n, finds over F₂ with k = 3 and n = 5, 6, 7 exactly 14 subspaces on which every seed fails, one for each polynomial divisible by t²(t + 1)², all of rank 2 and of the predicted form, and finds no such subspace among the 11,011 subspaces of dimension 4 of F₃⁶ for any of the 729 characteristic polynomials. E64 lists the solutions of a^x + b^y = c^z for bases up to 30 and powers up to 10²⁴: 263 triples have a solution, 10 have two and one has three; 18 solutions have all exponents at least 2, each with a square, and none has all exponents at least 3. It checks the equation of Pillai for bases up to 30, the windows a^m + b^m − c^m for bases up to 40, and the sign rule of R99 in 337 instances with one row, 83 of them with n − 1 planted failing shifts, 285 instances with two rows and 799 parity classes. E65 compares the formula of R100 with enumeration for 720 pairs of matrices and 1,321 pairs of rows over Z/4, Z/8, Z/16, Z/9, Z/27 and Z/25, and checks steps 1 and 2 of R101 on 1,018 subspaces over F₂ and F₃ against every projection and every linear map. All four end with every check passed.

**Status of R96 to R101.** Proved here without hypothesis: R96, R97, R99 and R100. R96 and R97 use R93, R40 and R41 and standard facts of Galois theory and of algebraic geometry; the facts are named in the [Proofs tab](proofs.md). The dictionary of R98 is immediate; its counts are theorems quoted from abstracts, and one sentence is Beal's conjecture, marked. R101 rests on two cited theorems that were not read in full. The search described in the tab [Recent work and avenues](recent-work.md) found the case of conjugate roots of R96 and the forms of step 1 of R97 in the literature, and found neither the general case of R96 nor R97 itself; a search of this size does not show that they are new. Lean theorems prove the two bounds of R99 on the failing shifts, by the sign changes and by the number of terms, for a sum of exponential terms at integer arguments, and they check steps of R96, R97, R98, R100 and R101; the Formal verification section says which. No mathematician has reviewed the six results.

## Related work

A literature search of 11 December 2026 found published work that contains or anticipates the results below. The table names the work and what this report adds to it. The search covered the web, Crossref and arXiv, and was not exhaustive; the [Referee review tab](referee-review.md) describes it and says how each paper was read.

| Result | Published work | Added here |
| --- | --- | --- |
| R54, the bound for any G and any weights | [Forbes, Saptharishi and Shpilka 2014](https://doi.org/10.1145/2591796.2591816), Lemma 3.10; the case e\_j = j in [Forbes and Shpilka 2012](https://doi.org/10.1145/2213977.2213995) (not read in full); the strong form and the form for more rows in [Forbes and Guruswami 2015](https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2015.800); the count k(n − k) as stated in [Guo 2024](https://doi.org/10.1007/s00037-024-00256-1) | The width of each subspace; the reading as windows of a Krylov sketch; the sign rule; two variants of A37 |
| R38, no transform of a rank level vanishes | [Chihara and Stanton 1990](https://doi.org/10.1016/0021-9045%2890%2990072-X), Theorem 6.1 | Sets of ranks; the explicit inverse; the counterexample for relative kernels |
| R26 and R36, stacked seeds on the whole space | [Brent, Gao and Lauder 2003](https://doi.org/10.1137/S089548010139388X), Theorem 5; [Chen and Tseng 2013](https://doi.org/10.1016/j.ffa.2013.05.006) (not read in full); [Aggarwal and Ram 2022a](https://doi.org/10.1016/j.ffa.2021.101982); [Ram 2026](https://doi.org/10.1017/fms.2026.10193); blocking over F₂ in [Harrison, Johnson and Saunders 2016](https://doi.org/10.1016/j.jsc.2015.06.005) | The law on a proper subspace and for relative kernels; stacks priced by class |
| R6, linearized sketches of strength ℓ | The codes of Delsarte 1978, cited in the Sources, later named after Gabidulin | The reading of the code as a sketch |
| R42, invertible stacks with equal row counts | Knüppel and Nielsen 2003, as quoted in Corollary 2.4 of [Aggarwal and Ram 2022b](https://doi.org/10.1016/j.ffa.2022.102081) | Unequal rows; rows that do not divide n; the Hall bound on subspaces |
| R43, the reflection identity | The functional equation of the L-function of an even character ([Keating and Rudnick 2014](https://doi.org/10.1093/imrn/rns220), Section 3) | The factorization of the orbit transform; the criterion |
| R29 to R32, balance over lines and levels | [Delsarte 1976](https://doi.org/10.1016/0097-3165%2876%2990017-0) (not read in full); [Brouwer, Cohen and Neumaier 1989](https://doi.org/10.1007/978-3-642-74341-2) (not read in full) | The closed forms for Krylov families; the signs for two and three rows |
| R27 and R31, the pair law by distance | [Gruica and Ravagnani 2022](https://doi.org/10.1137/21M1428947), Theorem 2.2 | The lift law for every distribution |
| R51, any q − 1 subspaces share a seed | [Tingley 1991](https://doi.org/10.1080/0025570X.1991.11977584) (not read in full): q subspaces of one dimension have a common complement | The Krylov case; the carry principle |
| R10, semifield multipliers | Spread sets; the balanced families of [Byrne and Ravagnani 2020](https://doi.org/10.1016/j.jcta.2019.105169) (not read in full) | The application to A23 and A24 |
| R15, conservation and the minimax value | The count of complements; [Yao 1977](https://doi.org/10.1109/SFCS.1977.24) (not read in full) | The version for flags, R16 |
| R46 to R48, product, order and period | [Zierler and Mills 1973](https://doi.org/10.1016/0021-8693%2873%2990170-1) (not read in full); [Everest and others 2003](https://doi.org/10.1090/surv/104) (not read in full) | The count H; the linear section; R49 |
| R24 and R25, the cut ranks do not decide | [Buss, Frandsen and Shallit 1999](https://doi.org/10.1006/jcss.1998.1608), Corollary 10 | The two examples |
| R21, the probe law | [Freivalds 1979](https://doi.org/10.1007/3-540-09526-8_5) (not read in full) | The combination with rank additivity |
| R2, the kernel law | [Bender and others 1992](https://doi.org/10.1016/0097-3165%2892%2990093-A) (not read in full) and Ram 2026 for the counts of subspaces by profile | Relative kernels; Z/N; the inverse laws |
| R35 and Hypothesis S | Decidability of the Skolem problem under conjectures: for simple sequences in [Bilu and others 2022](https://arxiv.org/abs/2204.13417) (not read in full), and under a strengthening of Cramér's conjecture in [Luca, Ouaknine and Worrell 2026](https://arxiv.org/abs/2607.15510) (not read in full) | Nothing in the mathematics. R35 depends on Hypothesis S, for which Lean proofs were posted in December 2026 (addition of 15 December 2026). R46 to R50 hold without a hypothesis |
| A22, A27 and A28, Jacobi–Trudi determinants over F\_q | [Blasiak, Dwivedi and Grinberg 2023](https://doi.org/10.1016/j.ffa.2023.102262) (not read in full), after Anzis and others (B28) | The first moment by the pair count R8; A28 is not derived |
| R54 over small fields | Rank condensers and subspace designs over fields of fixed size: [Cohen, Doron and Goldgraber 2026](https://arxiv.org/abs/2609.32834) (not read in full); [Guo and others 2026](https://arxiv.org/abs/2604.13431) (not read in full) | Nothing: R54 needs an element of order at least n |
| Failure of several subspaces at one shift | The simultaneous Skolem problem of [Bacik and Varonka 2026](https://arxiv.org/abs/2601.18349) (not read in full) | R46 decides simultaneous preservation, not simultaneous failure. Given item C32 of list C, simultaneous failure is decidable as well, by intersecting the computed zero sets; R86 works this out: the whole classes of simultaneous failure need no hypothesis, and the finite part is conditional on C32 |

The last four rows come from a direct search of arXiv, read at the level of the abstracts. The first fifteen are the rows of the [Referee review tab](referee-review.md).

## Theorems of the literature reached by the same tools

The results R1 to R53 were found by asking what the AARD statements have in common. This section turns the tools on statements of the literature: those of list B of the known values and those cited in the Sources. Some are contained in a theorem here, some are used, and some are out of reach. One of them leads to a further result, R54.

| Statement of the literature | What the theorems here give | Where |
| --- | --- | --- |
| Critical theorem of Crapo and Rota (B5) | Contained and extended: the kernel law for every linear family, every kernel dimension and relative kernels, the law over Z/N, and the inverse laws | R2, R5, R34, R37 |
| Lemma of Eberly on the first d\_x outputs (B26) | Contained: the kill law for one vector | R1 |
| Wozencraft count of pairs (B29) | Contained and extended to every family with bijective evaluation maps, finite semifields included | R10 |
| Theorem of Kaltofen and Saunders (B6); theorem of Pan and Zhao (B8) | Contained: the cases χ = t^n and χ = t^n − f of the generic-position theorem for every nonderogatory Z | R12 with Schwartz–Zippel |
| Rank condenser of Forbes and Shpilka (B24), and its weighted form, Lemma 3.10 of Forbes, Saptharishi and Shpilka | Contained. Any increasing weights and any G with nonzero minors are in the lemma of 2014. Added here: the bound for each subspace by its width, several subspaces, and the reading as windows of a Krylov sketch. The strong form and the form for more rows are those of Forbes and Guruswami | R54 |
| Lemma A37 of the known values | Two variants proved from the Jacobi–Trudi identity and the principal specialization (B23). The transcribed statement fails in test E29 and awaits a comparison with Section 11 of the paper | R54 |
| Theorem of Rosenbrock on controllability indices | Contained in module form, over every field, with an explicit transfer step | R42 |
| Theorem of Lindström and Wilf on meet matrices | Contained as the case k = n of the kernel law for every rank | R37 |
| Theorem of Lovász on spaces spanned by maps of rank one | Derived again from the matroid intersection theorem | R42 |
| MacWilliams identity | Used in a new setting: the law for biased and sparse seeds | R4 |
| Rank-metric designs and the scheme of bilinear forms (Delsarte) | Used: strength, and the transforms of the rank indicators; in addition none of these transforms vanishes | R6, R38 |
| Lang–Weil estimate | Used: the component rule for the failure probability | R14, R40 |
| Skolem–Mahler–Lech theorem; Berstel and Mignotte; Evertse, Schlickewei and Schmidt (B16 to B19) | Used. For window sequences the whole failing classes are computed with an explicit period, and simultaneous preservation is decided without Hypothesis S | R46 to R50 |
| Lemma of Gabizon and Raz (B25) | Not reached: for the entries α^(ij) the extreme terms of the expansion can involve several bases | None |
| Blokhuis and Lavrauw (B20); butterfly preconditioners (B27); the sparse preconditioners of Mulders (B13 to B15); matrix-tree theorem (B31); pentagonal number theorem (B32) | Not reached | None |

**R54, weights of bases.** Let G be a k × n matrix with every k × k minor nonzero, e\_0 < … < e\_(n−1) integers, and A\_α = G·diag(α^(e\_j)) for α ≠ 0. For a subspace W of dimension k, the Cauchy–Binet formula gives det(A\_α B\_W) as the sum over J of \[G\]\_J·\[W\]\_J·α^(e(J)), where e(J) is the sum of the e\_j with j in J. The sets J with \[W\]\_J ≠ 0 are the bases of a matroid. The greedy basis in the order of the columns, J\_min, is lighter than every other, and the greedy basis in the reverse order, J\_max, is heavier; this is Gale's theorem, proved in the [Proofs tab](proofs.md). So the determinant is not the zero polynomial, and A\_α fails on W for at most width(W) = e(J\_max) − e(J\_min) nonzero α. The width is at most the sum of the k largest e\_j minus the sum of the k smallest.

Prior work. For any weights and any G with nonzero minors, the non-vanishing of the determinant and the bound on its degree are Lemma 3.10 of [Forbes, Saptharishi and Shpilka 2014](https://doi.org/10.1145/2591796.2591816), proved there by the same expansion and a greedy argument. The bound by the width of the single subspace W is the refinement made here.

- **The condenser of Forbes and Shpilka.** For e\_j = j and G = (γ^(ij)) with γ of order at least n this is the family of B24. The bound width(W) ≤ k(n − k) is stated by Guo (2024, Lemma 2.4 and Corollary 2.5), who credits Forbes and Shpilka, Forbes, Saptharishi and Shpilka and Forbes's thesis, and e(J\_max) ≤ nk − C(k + 1, 2) is Theorem 4.1 of Forbes and Shpilka, whose proof is this expansion at the heaviest basis. The width is a bound for each subspace: it is 0 for a coordinate subspace, and k(n − k) only when {0, …, k − 1} and {n − k, …, n − 1} are both bases.
- **Several subspaces.** Some W\_i fails for at most the sum of the widths, so any set of more nonzero parameters than that contains one that preserves all of them.
- **Windows.** For Z with the eigenvalues γ^(e\_j) and a cyclic seed, the window at shift m is A\_α at α = γ^m. At most width(W) shifts fail in a period of γ. The products of the eigenvalues coincide in classes, so A29(ii) does not apply, and its conclusion holds in a stronger form: among any width(W) + 1 shifts of a period one preserves W. For |γ| > 1 the heaviest basis is the dominant product of R50.
- **Signs.** Over an ordered field with every minor of G positive, the positive α that fail are at most the sign changes of the coefficients, and none fails when the Plücker coordinates of W have one sign. This is the statement of R28 for the family.
- **The shift, and A37.** For the shift and the seeds s(α) = (u\_j·α^j), the sketch is diag(α^(−i))·T\_k(u)·diag(α^j) with T\_k(u) the triangular Toeplitz matrix of A37. For u\_m = h\_m(1, γ, …, γ^(n−1)) its minors are the Schur functions s\_λ(1, γ, …, γ^(n−1)) with λ in a k × (n − k) box. For γ of order at least n they are all nonzero exactly when the order is at least 2n − k; with k factors in place of n they are nonzero for every order at least n. These are two variants of A37. As transcribed in the known values, with n factors and order at least n only, the statement fails in test E29. Whether the lemma of the paper is one of the two variants can only be read from its Section 11, which was not available here. The sketch then fails on W for at most k(n − k) nonzero α. A16(i) states k(n − 1) for every nonderogatory Z; the known values do not spell out its curve, so the two counts are set side by side without a claim that the seeds are the same.
- **Outside the hypothesis.** If a minor of G vanishes, the determinant can be zero for every α. The instance with Z = diag(8, 4, 2, 1) in the obstruction table is one.
- Strong form. Count each failing α with its rank loss k − rank(A\_α B\_W). The losses over the nonzero α add up to at most width(W), because α is a root of the determinant of multiplicity at least its rank loss. For e\_j = j this is the strong lossless condenser of [Forbes and Guruswami 2015](https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2015.800), who credit the remark on multiplicities to Guruswami and Kopparty.
- More rows than the dimension. Let G = (γ^(ij)) have t ≥ k rows, with γ of order at least n, and put ℓ = t − k + 1. Row i of A\_α is row 0 of the sketch at αγ^i, so the sketch with t rows contains the sketches with k rows at α, αγ, …, αγ^(ℓ−1), and it fails on W only if all ℓ of them fail. Among seeds whose sets {α, αγ, …, αγ^(ℓ−1)} are disjoint, such as the powers of γ^ℓ, at most ⌊width(W)/ℓ⌋ fail, and their rank losses add up to at most width(W)/ℓ. For e\_j = j this is the count of Theorem 2.8 of Forbes and Guruswami.
- Checks of the two forms. Test E46 finds no violation: the strong form on 23,976 subspaces, 19,476 of them exhaustive lists, and the form for more rows on 8,850.

Test E45 checks every statement of R54 on 99,886 subspaces for the family of Forbes and Shpilka and on smaller sets for the other parts. The count k(n − k) is attained.

## Obstructions and counterexamples

Each mechanism stops at a definite hypothesis, and each row below is an explicit instance found or checked by exhaustive enumeration.

| Hypothesis dropped | Instance | What happens |
| --- | --- | --- |
| Field large enough (generic ⇏ counting) | q = 2, χ = t²(t + 1)², k = 3, C spanned by 1, t + t³, t² + t³ in F₂\[t\]/(χ) | All 16 seeds in F₂⁴ fail, although f\_W is not the zero polynomial: 96 of the 256 seeds over F₄ succeed. By R41 every seed can fail only for k ≥ q + 1. Over F₂ it happens exactly when t²(t + 1)² divides χ, on 328 subspaces for n ≤ 8; over F₃ and F₅ no case exists for n ≤ 8. By R51 it needs ov(χ) ≥ 2, so it never happens for a squarefree χ. |
| Field large enough, flags | q = 2, n = 5, χ = t⁵ + t³ + 1 irreducible, flag b₁ = e₁, b₂ = e₃ + e₅, b₃ = e₂ + e₄ + e₅, b₄ = e₄ + e₅ | No seed gives a full rank profile. Each W\_i alone has 16, 12, 12 and 16 good seeds of 32. By R51 a family fails at every seed by cancellation inside classes of exponents; for a squarefree χ this takes at least q subspaces. |
| Cyclicity (counting ⇏ generic) | Z = C\_p ⊕ C\_p, p irreducible of degree 2 | Every plane is preserved with positive probability, yet the six minors span only 4 dimensions and no seed is injective in dimension 3. Two seeds with two rows each are invertible on the whole space (R42). |
| Linear parameter set | q = 2, χ = t⁶ + t³ + 1 (irreducible, period 9), k = 2, W = span(e₁ + e₅, e₂ + e₄ + e₅), s = e₄ + e₅ + e₆ | All 9 windows O\_k(Z, sZ^m) fail. The bound on the seed average is 0.714. The coset bound of R44 is 21.86 here, above the period 9, so it allows this. By R52 the planes that fail on a whole coset are the 21 lines over F₄, each on 2 of the 7 cosets. |
| Linear parameter set | A29(iv): Z = diag(1, −1, 2, −2) over Q | Every window fails. By R52 the coefficients cancel inside the classes of the products 2 and −2. |
| Uniform seed | Z = C\_g, n = 5, q = 3, x = e₁, m = 3, entries zero with probability 9/10 | Pr\[O\_m x = 0\] = 729/1000 instead of 1/27. |
| Associative form | F₈₁ with the dot product in place of λ(xy) | The duality R9 fails in 437 of 1,800 triples. |
| Frobenius form | F₂\[x, y\]/(x², xy, y²) | None of the 8 functionals gives a nondegenerate form, so no duality is available. |
| Bijective evaluation | Reducible g, units of F\_q\[t\]/(g) | A35: a matrix on which every multiplier fails exists for every rank. |
| Sketch size at least the rank | q = 2, n = 4, k = 2, rank A = 3 | Pr\[rank LA = 2\]·Pr\[rank AR = 2\] = 9/16, but Pr\[rank LAR = 2\] = 39/128. |
| Cut ranks decide existence | Alternating 3 × 3 matrices as a family on F³, W = F³ | All three cut ranks are 3 and h = 3, yet no member is injective over any field; checked over F₂, F₃, F₄, F₅ and F₇. |
| Ordered field (sign rule ⇏ characteristic p) | Unipotent Jordan block, seed e₀, rows 0 and 2 of the sketch, coordinates 0 and 1 | The minor is 2: nonzero over Q, zero in characteristic 2. For n = 8, 738 minors of order at most 3 that are positive over Q vanish modulo 2. |
| Fewer subspaces than a pencil (simultaneous preservation) | Any k × n matrix and the q + 1 subspaces between T of dimension k − 1 and W of dimension k + 1 | At least one member fails, for every matrix: exactly one or all of them (R30). Checked for 253,647,720 pairs of a pencil and a matrix. For Krylov sketches with a squarefree χ, any q − 1 subspaces share a good seed (R51). |
| Real spectrum (R35) | Z = \[\[0, −1\], \[1, −1\]\] over the integers, with eigenvalues of order 3; s = (1, 0), x = (0, 1) | The failing shifts are the multiples of 3, which is no parity class. This is also the equality case of the bound for p = 2. |
| Primitive modulo p (R35) | Z = \[\[0, −1\], \[1, 0\]\] over the integers and p = 3: χ = t² + 1 is irreducible modulo 3 with period 4, not 8; s = (1, 0), x = (1, 0) | The odd shifts all fail: a progression of modulus 2, below the bound (p^n − 1)/F = 4. |
| Rank one (R36) | Coordinate rows of costs 2, 3 and 6 and the identity of cost 7 on F₂³ | Greedy choice pays 11 and the optimum is 7. With costs 2N, 3N, 6N and 6N + 1 the ratio tends to 11/6. |
| Marginals in place of the joint law (R38) | T uniform on the even elements of GL₂(F₂), against T uniform on the odd ones | All 25 probabilities Pr\[T(U) ⊆ N\] agree, so the relative kernels do not identify the law of T. Pr\[T − I injective\] is 2/3 against 0. |
| One orbit of test subspaces (R39) | Krylov kernels for q = 3, n = 4, k = 2 and χ = t⁴ + 2t + 2 | Φ₂₀ divides F, so the cyclic system has rank 32 of 40. No single orbit of planes is invertible; the orbits of U₀ and of the line F\_q together are. The cause is A₂² = A₁A₃ at the characters of order 20 (R43). |
| No root of unity among the quotients of the products (R46) | Z = diag(1, −1) over Q, s = (1, 1), W₁ spanned by (1, 1), W₂ spanned by (1, −1) | W₁ fails exactly at the odd shifts and W₂ at the even ones. Each is preserved by every second window and no window preserves both: the product of two nonzero window sequences is zero. So simultaneous preservation cannot be read off the single sequences; the identity test on the product decides it. |
| Krylov form of the sketch (the non-vanishing A29(ii) and the dominant product of R50) | M = diag(8, 4, 2, 1), the sketch S with the rows (1, 1, 0, 0) and (0, 0, 1, 1), windows S·M^m, W spanned by (1, 0, 1, 0) and (0, 1, 0, 1) | det(S·M^m·B\_W) = 8^m − 4^m·2^m = 0 at every shift, so no window preserves W. The two common bases have the equal products 8·1 and 4·2 and opposite coefficients. Every Krylov sketch of M with a cyclic seed preserves W at all but finitely many shifts. The identity tests of R46 to R48 still apply. By R53 a stack of Krylov sketches with generic seeds has no vanishing minor and behaves like a Krylov sketch. |
| At most q − 1 subspaces (R51) | F₃, χ = t³ + t, companion matrix acting on rows (e₁Z = e₂, e₂Z = e₃, e₃Z = 2e₂); W₁ spanned by e₃, W₂ by e₁ + e₃, W₃ by e₁ and e₂ | The three have 18, 18 and 12 good seeds of 27, and every two share some, but no seed is injective on all three: the product of the three forms is s₁³s₃ − s₁s₃³, which vanishes on F₃³. χ is squarefree, so two subspaces always share a good seed. For n = 3, 94 of the 46,800 triples fail in this way. |

The first two rows show that simultaneous or even single preservation can be impossible over F₂ while every individual polynomial is nonzero. The third shows that the counting bounds need no cyclic vector up to the degree of the minimal polynomial.

## New constructions and exact predictions

Twenty-one constructions follow from the principles; each was tested by enumeration.

| Construction | Prediction | Test result |
| --- | --- | --- |
| Semifield multipliers: left multiplications of a finite semifield, n random elements of F\_q | A23, A24 and A34(i) hold verbatim (R10) | Dickson semifield of order 81: identity exact for 400 pairs (C, N); failing multipliers 8, 26 or 32 of 80 for two planes |
| Linearized sketches x ↦ π(h₀x + h₁x^q + … + h\_(ℓ−1)x^(q^(ℓ−1))) | Strength ℓ: the uniform-matrix law for every W of dimension at most ℓ (R6), with ℓ·n random elements | Over F₃₂ and F₆₄: constant 3/8, 21/32 and 21/64 over all W; the field family (ℓ = 1) varies from 3/8 to 1/2 |
| Any readout: replace the truncation by any surjection π of R onto F^k | Same first moment (1 − q^−k)/(q − 1) for every W and π | Exact for 2,330 pairs (π, W); for q = 2, n = 6, k = 3 the truncation had the largest worst case of the five readouts tried |
| Biased or sparse seeds | Exact weight-enumerator law (R4) | Exact in 60 cases; failure can be above or below the uniform value |
| Krylov sketches over Z/N | Exact socle law (R5) | Exact in 69 cases for N = 4, 6, 8, 9, 12 |
| Multipliers of any Frobenius algebra, for example group algebras (multi-level circulants) | Duality R9 | 0 violations in 10,800 triples over six algebras, two of them noncommutative |
| Probe of exact power for two-sketch recovery | Pass probability q^(−(rank A − rank LAR)) | Rank additivity exact for all seed pairs in 7 configurations |
| Stacked seeds: d independent seeds read as one sketch | Exact law R26, with dρ in place of ρ; injective for some d exactly when there is no common kernel | 86 laws over 29 families exact, 24 of them random tensors; 200 further families obey the criterion and the bounds on d |
| d seeds over F\_q in place of one seed over F\_(q^d) | The stack succeeds whenever the extension seed does (R26) | No exception in 31 cases; in 30 of them 8,274 good stacks against 4,968 good extension seeds, of 12,410 |
| Window sketches on a subspace whose coefficients a\_I have one sign, positive spectrum | No window fails (R28) | 300 subspaces, shifts −12 to 40: none failed |
| Pencil probe: the determinant of the sketch on two members of a pencil | The failing member is at a = −Δ(0)/Δ(∞), and every other member is preserved (R30) | 2,100 random pencils over F₃, F₅, F₇ and F₁₁ with k = 2, 3, 4: located in every case |
| Mixed stack: seeds with different numbers of rows | The recovering fraction is P\_d(W) of R36. On the F₂ instance a seed with 1 row and a seed with 2 rows recover W in 64 of 256 pairs, with 3 outputs where one seed needs 4 | 34 shapes of at most 3 seeds: exact |
| Stack of independent sketches of any distribution, each known only through its preservation probabilities | The stack is injective on L with probability Σ\_(T ⊆ L) μ(0,T) m₁(T) m₂(T), where m is the Möbius transform of each part's probabilities (R37) | 433 stacks of two in 15 shapes and 32 stacks of three in 5 shapes: exact |
| Shifted probes: the probabilities Pr\[T − A injective\] for all known matrices A | They determine the law of T through the kernel g(rank(A − B)) (R38) | 82 distributions in 16 cases recovered exactly |
| Orbit probes: preservation on the L multiples of the polynomial subspace U₀, for irreducible χ | A cyclic system for the kernel law, invertible exactly when gcd(F, X^L − 1) = 1; always for k = 1 and k = n − 1 (R39) | 1,280 systems: the criterion holds in 1,268 and fails in 12, all with n = 4 and k = 2 |
| Stacks with prescribed numbers of rows: seeds built by transfer steps from the generators of the invariant factors | An invertible stack of Krylov sketches with k₁, …, k\_d rows whenever (k\_i) is majorized by the degrees of the invariant factors, over every field; max(t, ⌈n/k⌉) seeds with k rows on the whole space (R42) | 313 similarity classes: 1,281 stacks built in 1,827 steps; the 252 excluded types have none |
| Kernel test for total failure: the k × k minors of the sketch, evaluated at every seed | The subspaces on which every seed fails are the Plücker vectors in the kernel of that matrix; a random sample of seeds is enough to certify that there is none (R41) | F₂ up to n = 8: 328 subspaces, all with t²(t + 1)² dividing χ; F₃ and F₅ up to n = 8: none |
| Identity test for several subspaces: the product of their window determinants at the first H shifts | Some window preserves all of them exactly when one of these products is not zero, over every field; H is the number of weights, far below the tensor order (R46, R47) | The order is exactly H in 36 random cases; 243 families over F₃, F₅ and F₇; the covering criterion in 240 families |
| Certificates for the failing shifts of one integer instance: whole classes by identity tests, then a dominant product, residues modulo a prime or a p-adic count | The periodic part of E(W) without hypothesis, and the complete list whenever a certificate applies (R48, R50) | 1,200 pairs (s, W); 592 instances with a dominant product; 98 of 136 by residues; 50 of 72 by the p-adic count, and Berstel's sequence |
| A run of H consecutive seeds α^m as one test set for every family of q − 1 subspaces | For primitive χ and t ≤ q − 1 subspaces, every run of H seeds holds one that is injective on all of them (R51 with R46 and R47) | F₃, n = 3 and 4, all 44,215 pairs of subspaces: the longest run without a common good seed is below H, and equals H − 1 in six of the nine types |
| Weighted condensers G·diag(α^(e\_j)), for any G with nonzero maximal minors and any increasing integer weights; the sketch of the shift with the seeds (u\_j·α^j) | At most width(W) nonzero α fail on W, and at most k(n − k) for e\_j = j (R54) | 99,886 subspaces for G = (γ^(ij)), 6,000 for random G and weights, 4,500 for the shift: no exception; the count k(n − k) is attained |

A family of strength ℓ needs at least ℓ·n parameters when m ≤ n, by the Singleton bound for the dual rank-metric code. Krylov sketches (ℓ = 1) and the linearized sketches meet this bound.

## Tests

Every prediction held wherever the hypothesis of its principle held, and failed exactly where the hypothesis was dropped. The tests enumerate every parameter value and compare exact fractions, except E9 and E14, which sample multipliers and seeds, one configuration of E30, which samples subspaces, parts of E32 and E35, which sample matrices and subspaces, and E37 to E45, which draw matrices, subspaces or weights at random. Parts of E39 to E43 use floating point. E46 compares the laws with published formulas and repeats the kernel law in a second implementation. E47 tests the additions R55 to R68, E48 the second set, R69 to R75, E49 and E50 the third, R76 to R79, and E51 and E52 the fourth, R80 to R83. E53 to E58 test the additions of 15 December 2026, R84 to R91: E53 enumerates every subgroup of S\_2 to S\_6 and draws part of its polynomials at random, E54 to E58 draw seeds, subspaces and matrices at random, and E55 fits coefficients in floating point with 70 digits. E59 to E61 test the third set of that day, R92 to R95: E59 and E60 enumerate every parameter and every seed for programs, matrices and subspaces drawn at random, and E61 draws its instances at random, searches every pair of maps of four coordinates and every plane over F₁₁ and F₁₃, and checks one identity by computer algebra. E62 to E65 test the fourth set, R96 to R101: E62 enumerates every subgroup of the affine groups of Z/m for the prime powers m up to 16 and computes exactly in 40 number fields, E63 enumerates every subspace and every seed over F₂ and F₃ in the cases it names, E64 enumerates the powers in a box and draws its instances for the sign rule at random, and E65 enumerates modules over Z/p^k for matrices drawn at random and every linear map for subspaces of small tensor products. "Exact" in the table means that prediction and enumeration agree as fractions for every case in the Size column. The enumeration is exhaustive only over the small parameters named there, and larger cases are sampled where the row says so. The 66 scripts E1 to E65 run in about ten minutes in total. The long searches of X42 take about 25 minutes more and are run separately; their output is appended to the results log.

| Test | Family | Checked | Size | Result |
| --- | --- | --- | --- | --- |
| E1 | Random tensors, rank-one slices, diagonal scalings, Krylov, over F₂, F₃, F₄, F₅, F₈, F₉ | R2, R3 | 240 cases | Exact |
| E2 | Krylov, six characteristic polynomials | R7, R8, R9, A19 | All seeds | Exact |
| E3, E3b, E16, E20, E25 | Krylov, irreducible χ, flags | R16, R22 | All flags, up to 3,255 | Bounds hold; floor exact for r = 2 and broken for r ≥ 3 |
| E4 | Five matrices, four derogatory | R23 | 200 sets | Exact |
| E5 | Two-sided sketches | R21 | 7 configurations, all seed pairs | Exact |
| E6 | Shift with unit seeds | A22, A27 | 46 subspaces | Exact |
| E7 | Biased and sparse seeds | R4 | 60 cases | Exact |
| E8 | Krylov over Z/N | R5 | 69 cases | Exact |
| E9 | Six Frobenius algebras | R9 | 10,800 triples | 0 violations; both controls fail as predicted |
| E10 | Dickson semifield of order 81 | R10 | 400 pairs, 200 matrices | Exact |
| E11 | Linearized sketches over F₃₂, F₆₄ | R6 | All W | Uniform law for dim W ≤ ℓ |
| E12 | Krylov, all W | R15 | 6 configurations | Mean exact |
| E13 | Krylov, pairs of subspaces | R19, R20 | All pairs | Both signs; CRT independence exact |
| E14, E21 | Six Jordan types over F₁₀₁; C\_p ⊕ C\_p | A4, R13 | Random evaluation; all planes | Span 10 of 10 when nonderogatory; 9 and 7 of 10, and 4 of 6, when derogatory |
| E15, E18, E23 | n = 4 and 5, k = 2 | R14 | 9 primes; 2,823 planes; k = 3 at 4 primes | Classification exact; component rule supported for k = 3 |
| E17 | Windows of one sequence | A29(iv), A30(ii) | All (W, s) | Equal for primitive χ; total failure for period 9 |
| E19 | Integers | Truncated q-binomial identity | q ≤ 9, d ≤ 10 | Holds |
| E22 | Field multipliers, arbitrary readout | R3 | 2,330 pairs | Exact |
| E26 | Random tensors over F₂ and F₃, the F₂ instance, alternating matrices | R24, R25, wire rules of R26 | 240 families, 300 rank checks | No violation; cut ranks equal over F₂ and F₄ |
| E27 | Krylov and random tensors, stacked seeds | R26 | 86 laws, 200 families, 31 field comparisons | Exact; no exception |
| E28 | Every kernel; Krylov; random tensors | R27 | 6 configurations, 18 families | Exact |
| E29 | Pascal matrix; Toeplitz minors of A37 | R28, A37 | 3,984 minors; 10 primes | A37 as transcribed fails for orders n to 2n − 2 |
| E30 | Diagonalizable Z over Q with positive eigenvalues | R28, A29(ii), A31(iii) | 106,032 subspaces | No violation; sharp for k = 1 |
| E31 | Two-row Krylov sketches, Z without eigenvalue in F\_q: irreducible, reducible and derogatory | R29 | 20 matrices, two seed distributions | Exact in all 40 cases; the balance fails with an eigenvalue and with three rows |
| E32 | Every k × n matrix in six parameter sets, 4,000 random matrices in three more | R30 | 33,352,107 stars; 253,647,720 pencil–matrix pairs; 1,137,480 extensions; 2,100 pencils over F₃ to F₁₁ | No mismatch |
| E33 | Krylov sketches, a random linear family, three fixed matrices with unequal weights, all matrices | R31, R30 | 8 parameter sets, 5 or 6 distributions each; 607 identities | Exact |
| E34 | Four distributions for the law; Krylov sketches with irreducible χ for k = 2, 3, 4; every χ without factors of degree below 3 for q = 2, n = 6 | R32 | 148 identities; closed forms in 11 parameter sets; 17 three-row matrices; 1,820 sign evaluations | Exact; signs as predicted |
| E35 | Krylov sketches: Krylov, invariant and generic subspaces; all subspaces for three rows | R33 | 2,026 Krylov, 5 invariant and 87 generic subspaces; 1,395 and 11,811 subspaces typed; 7 families for the shares | Exact |
| E36 | Krylov sketches, a random linear family, fixed matrices with unequal weights, one fixed matrix, all matrices | R34 | The inverse for 33 triples (q, n, k); 66 distributions in 12 parameter sets, 5 of them with n > 2k; 29,417,882 ordered pairs for the joint law; the spectrum of the matrix in the 33 triples | Exact |
| E37 | Integer data: symmetric matrices, and companion matrices with χ primitive modulo 2, 3, 5 or 7 | R35, A30(iii) | 333 matrices with prescribed failing shifts; 480 instances in 12 parameter sets for the bound F; one equality case and two controls | Exact; F is attained in 11 of the 12 sets |
| E38 | Lists of random maps over F₂ and F₃; Krylov and random linear families; coordinate maps of triples | R36 | 240 lists; 36 families; 34 mixed shapes and 35 cost pairs on the F₂ instance; 2 systems of triples; 7 matrices | Exact; E\[D\] against its series to 12 digits |
| E39 | Krylov sketches, a random linear family, products of low rank, mixtures with every rank, all matrices; stacks of two and three independent sketches | R37 | The inverse of the whole system for 34 triples (q, n, k), 10 of them with k = n; 104 distributions in 16 parameter sets, 26,094 kernel probabilities; 433 stacks of two and 32 of three; the bound A in 952 cases | Exact; singular values and A in floating point |
| E40 | All matrices of a given size over F₂, F₃, F₅ and F₇ with random and structured laws; GL₂(F₂); Krylov families for the seed shifts | R38 | The counterexample; the rank of the family for 19 triples (q, m, n); the transform at 20,637 matrices; 82 distributions recovered; 60 rank levels and 12,330 rank events; 10 charts of graphs; 12 Krylov families | Exact; Fourier transforms for odd q and singular values in floating point |
| E41 | Krylov sketches in the field model for irreducible χ over F₂, F₃, F₅, F₇, F₁₁ and F₁₃; all orbits of k-subspaces in four cases | R39 | The setup in 61 cases; the criterion in 1,280 systems over 18 pairs (q, n), n up to 10 for q = 2; 9 kernel laws recovered; the failing case and its repair | Exact; the character-sum formula and one comparison of laws in floating point |
| E42 | Krylov sketches over F₂, F₃, F₅, F₇, F₁₁ and F₁₃: every χ up to degree 7 over F₂ and F₃, every similarity class up to n = 5 over F₂ and n = 4 over F₃, the field model for irreducible χ | R40–R45 | The component rule in 135 cases; independent minors for k ≤ q in 3,429 pairs and Serre's bound on 1,394,433 subspaces; the F₂ list for n ≤ 7 and none over F₃ for n ≤ 7; 1,281 stacks built and 252 types excluded; the Hall bound in 22,380 cases; the reflection identity in 356 systems; the coset bound in 28 cases; the seed-shift transform on 2,574 subspaces | Exact, except the character sums and transforms, which are in floating point; random subspaces, stacks or seeds in four parts |
| E43 | Windows of one sequence: integer matrices with prescribed spectra, companion matrices, random data over F₃, F₅, F₇ and a large prime field; in the last part arbitrary sketches S moved by a matrix M | R46–R50 | Product recurrences in 25 integer instances and 243 families over finite fields; the order in 72 cases and the weight polynomial on 15 Jordan types; the period for 13 matrices and 1,200 pairs (s, W); 780 triples (χ, p, k) with χ primitive modulo p; a dominant product in 592 instances, residues in 136, the p-adic count in 73; sketches outside the Krylov family in 105 instances and 554 pairs | Exact, except the eigenvalues of 166 symmetric matrices and one comparison of periods, which are in floating point; random matrices, seeds and subspaces in most parts |
| E44 | Krylov sketches of every monic χ of small degree over F₂, F₃ and F₅; irreducible χ in Frobenius coordinates; integer stacks of two or three seeds | R51–R53 | The minors as functions in 6,170 pairs (χ, k); total failure on 30,816 subspaces; common good seeds for 2.5 million pairs and 46,800 triples of subspaces; runs of windows for 44,215 pairs; class sums in 24 cases and for A29(iv); 70 stacks | Exhaustive and exact, except the stacks, whose seeds and subspaces are random; small determinants modulo q are computed in floating point and rounded |
| E45 | Condensers G·diag(α^(e\_j)) over F\_p and Q; Krylov windows with the eigenvalues γ^(e\_j); the shift with seeds on a curve | R54 | 99,886 subspaces for the family of Forbes and Shpilka, exhaustive for four parameter sets; 6,000 with random G and weights; 3,000 sets of four; 870 window instances; 480 over Q; 4,500 for the shift | No exception; the count k(n − k) is attained; both controls fail as predicted |
| X42 | The long searches: every χ over F₂ with n = 8 and over F₃ with n = 9, one χ per translation class over F₃ and F₅ with n = 8; the planes of the field with q⁴ elements for q = 17, 19 and 23 | R41, R43 | 239 failing subspaces over F₂ for n = 8, all with t²(t + 1)² dividing χ; none over F₃ for n = 8, nor for n = 9 with k = 4 and 5; none over F₅ for n = 8; 6, 0 and 10 failing orbits of planes | Exact searches; the orbit test in floating point. Run separately, about 25 minutes |
| E46 | Published formulas and a second implementation: stacks of Krylov sketches, the condenser of R54, character sums, subspaces by profile, relative kernels | R2, R26, R39, R43, R54 | 16 stack laws; 32,826 subspaces for the condenser; 295 characters; 14 operators with 14,652 subspaces; 54 instances with 1,216 kernels; 464 partition sums | Agree as exact fractions with Brent, Gao and Lauder, with the counts of splitting subspaces and with the counts by profile; the two implementations agree; the L-function identities hold to 11 digits |

The tests outside the Krylov family are E1, E9, E10, E11, E22 and parts of E26, E27, E28, E32, E36, E38, E39, E40, E43 and E45. The full output of every test is in the results log sent with this report.

## Formal verification

The Lean project states six results of the report in full and checks proof steps of fifty-five more; forty results have no Lean theorem. Its 208 theorems compile in Lean 4.36.0 against Mathlib v4.36.0 with no sorry, and the 167 audited depend on no axiom beyond propext, Classical.choice and Quot.sound. No file of the AARD archive is imported. One file, SkolemBridge, copies the definitions of three parts of the statement of item C32 from that archive and takes the three parts as a hypothesis; its theorem, for R84, is conditional on list C and checks nothing of C32. THEOREMS.md in the project lists, for every theorem, the result it supports and the Mathlib theorems that its compiled proof calls.

| Coverage | Results | What the Lean theorems state |
| --- | --- | --- |
| Stated in full | R1, R2, R17, R25, the equivalence of the rank events in R21 and the main statement of R92 | The kill law and the kernel law for every linear family over a finite field, with relative kernels, and their Krylov instances (file Family); the two-sided rank event; the statement on merged invariants, as a statement about functions of three ranks; uniform loss as a count; for a path given as a linear system, the branch law, the law of the terminal quantity and the criterion of R92, in the forms ker A ≤ ker B and rank (A; B) = rank A (file Paths). The closed form of the Möbius function of the subspace lattice is not formalized |
| Proof steps | R3, R9, R10, R12, R15, R16, R18, R22, R24, R26 to R30, R32, R34, R36 to R39, R41 to R43, R46 to R52, R54, R56, R61, R62, R65, R68, R70, R76 to R80, R83, R84 (conditional on list C), R87 to R89, R91, R94, R96 to R101 | Counting, linear-algebra and arithmetic steps, named in the two tables below and in THEOREMS.md. The paragraphs under the tables say what is left to the written proofs. For R89, for R94 and for R28 with R99 the main statement is itself a Lean theorem, in the form that the proof uses: the box test for u·A₁^(e₁)⋯A\_t^(e\_t)·v, the criterion and the length bounds for u·A\_w·v, and the rule of signs for a sum of exponential terms at integer arguments |
| None | R4 to R8, R11, R13, R14, R19, R20, R23, R31, R33, R35, R40, R44, R45, R53, R55, R57 to R60, R63, R64, R66, R67, R69, R71 to R75, R81, R82, R85, R86, R90, R93, R95 | The written proofs and the tests are the only evidence |

Who checked what. Claude wrote the proofs, the Lean files and the tests in the sessions that Kareem Ibrahem directed. Kareem Ibrahem proposed statements or derivations behind R26, R29, R36 to R39 and R46 to R50, as the Status table records. The checks of the proofs are the Lean theorems above, the tests, and the comparison of test E46 with published formulas. No mathematician has reviewed the proofs independently.

| Lean theorem | Content | Supports |
| --- | --- | --- |
| fiber\_card\_eq\_ker\_card, card\_eq\_ker\_mul\_image | Every fibre of a homomorphism of finite groups has the size of the kernel | P1, R1 |
| first\_moment\_exchange, union\_bound | Expected number of killed points; failure count is at most the first moment | R3 |
| q\_bonferroni | Truncated q-binomial identity for the q-Pascal array | R3 sandwich |
| kill\_events\_correlate | For subgroups H₁, H₂ of a finite group G: \|H₁\|·\|H₂\| ≤ \|H₁ ∩ H₂\|·\|G\| | R18 |
| regular\_family\_identity, failing\_multipliers\_bound | A23 and the count behind A24 for any family with bijective evaluation maps, semifields included | R10 |
| flag\_union\_bound, flag\_bound\_arith | Counting core of the r/q rank-profile bound | R22 |
| orthogonal\_map\_of\_adjoint, index\_formula, duality\_index, duality\_fail\_iff | The duality for any nondegenerate form and adjoint pair of automorphisms | R9, A19(iv) |
| two\_sided\_rank, two\_sided\_matrix\_rank | rank(LAR) = rank A exactly when rank(LA) = rank A and rank(AR) = rank A | R21, A15(iv) |
| no\_merged\_invariant | An additive and multiplicative function of the three cut ranks with value 1 at (1, 1, 1) is one of the three | R25 |
| stack\_ker, recover\_by\_stacking | The kernel of a stack is the intersection of the kernels; without a common kernel, at most dim W members already have none | R26 |
| rank\_le\_hall | rank T ≤ dim W − dim U + dim T(U) for every subspace U | R24 |
| adjacent\_sum\_of\_line\_balance, complement\_eigen, mean\_product\_of\_eigen, cov\_signs | If the values sum to 0 on every block, each point lies on c blocks and two points share at most one, the neighbours of a point sum to −c times its value; the sum over the other points; the mean product for an eigenvector; the two signs | R29 |
| failure\_inherits, extension\_preserved\_iff | A failure of T is a failure of every subspace containing T; if S is injective on T and y is not in T, then S is injective on T + ⟨y⟩ exactly when y is not in T + ker S | R30 |
| det\_pencil, pencil\_two\_failures, pencil\_rest\_preserved | The determinant is affine along a pencil; two zeros force all; a zero and a nonzero value leave every other member nonzero | R30 |
| shadow\_energy\_le, cov\_sign\_pos, cov\_sign\_neg | If g = Mδ, a = Mᵀg and Ma = λg with λ ≥ 0, then the sum of g² is at most λ times the sum of δ²; the sign of p(φ − p) ∓ cv when v ≤ p(1 − p) | R32 |
| q\_binomial, inverse\_coefficient | The q-binomial theorem; the sum over j of (−1)^j q^C(j+1,2) \[i, j\] equals the product of 1 − q^l for 1 ≤ l ≤ i | R34 |
| stack\_gain\_antitone, price\_bound | The gain of a member can only fall as the stack grows; a set whose members cost at least π per unit of rank, with ranks adding up to at least k, costs at least πk | R36 |
| q\_binomial\_hom, full\_inverse\_coefficient, full\_inverse\_coefficient\_zero | The homogeneous q-binomial theorem; the sum over u of (−1)^u q^C(u,2) (q^i)^(m−u) \[m, u\] equals the product of q^i − q^l for l < m, and is 0 for i < m | R37 |
| shift\_transform, shift\_transform\_ne\_zero | For r ≤ n ≤ m the sum for the transform of the full-rank indicator equals (−1)^r q^C(n,2) times the product of q^(m−r−l) − 1 for l < n − r, and is not 0 for q ≥ 2 | R38 |
| gb\_eq\_one\_add, level\_transform\_valuation, level\_transform\_ne\_zero | Gaussian binomials are 1 modulo q; for k ≤ m the sum for the transform of the indicator of rank k is q^C(k,2) times an integer congruent to (−1)^k modulo q, and is not 0 for q ≥ 2 | R38 |
| reduced\_weight, orbit\_bad\_count | (1 + q + … + q^(D+1)) − q(1 + … + q^D) = 1; (q^(a+1) − 1)(q^(b+1) − 1) − q(q^a − 1)(q^b − 1) = (q − 1)(q^(a+b+1) − 1) | R39 |
| homogeneous\_eval\_ne\_zero, exists\_eval\_ne\_zero\_of\_totalDegree\_lt, serre\_affine | A nonzero form of degree k ≤ \|K\| over a finite field K has a nonzero value on K^n, and so has a nonzero polynomial of total degree below \|K\|; (q − 1)(k q^m + 1 + q + … + q^(m−1)) + 1 = k q^(m+1) − (k − 1) q^m | R41 |
| transfer\_choice, submodule\_dim\_bound, flattest\_le\_iff | In every field c ≠ 0 or c + 1 ≠ 0; j·e + Σ\_(i\<j) (d\_i − e) = Σ\_(i\<j) d\_i when e ≤ d\_i; ⌈n/d⌉ ≤ k exactly when n ≤ dk | R42 |
| orbit\_transform\_factor, two\_root\_criterion | With the reflection identity, q·A\_(k−1)·conj(A\_(n−k−1)) − A\_k·conj(A\_(n−k)) = q^(n−k−1)(A\_(k−1)A\_(k+1) − A\_k²)/A\_(n−1); A₁A₃ − A₂² = −(ω₁² + ω₁ω₂ + ω₂²) | R43 |
| bilinSeq\_recurrence, bilinSeq\_eq\_zero\_of\_first, bilinSeq\_eq\_zero\_of\_run, class\_identity\_test | A sequence u·A^m·v satisfies the recurrence of the characteristic polynomial of A. If its first N terms vanish it is zero; N consecutive zeros are followed by zeros only; N zeros on the shifts a + Lj make the whole class zero | R46, R48 |
| bilinSeq\_kronecker, simultaneous\_identity\_test, family\_identity\_test | The product of two such sequences is the sequence of the Kronecker product. The product of any finite family that vanishes at the first N₁⋯N\_t shifts vanishes at every shift | R46 |
| sym\_power\_count, class\_nondegenerate | There are C(N + t − 1, t) multisets of size t on N elements. If every root of unity of the form a/b has order dividing L, then a^L = b^L or their quotient is no root of unity | R47, R48 |
| progression\_modulus\_bound, window\_gap, dominant\_sum\_ne\_zero | A set with at most F elements in every run of P consecutive integers that contains a progression of modulus d has P ≤ dF; (p^k − 1)(p^(n−k) − 1) < p^n − 1; a term larger in absolute value than the sum of the others is not cancelled | R49, R50 |
| general\_sketch\_no\_window | For M = diag(8, 4, 2, 1), the sketch S with the rows (1, 1, 0, 0) and (0, 0, 1, 1) and W spanned by (1, 0, 1, 0) and (0, 1, 0, 1), det(S·M^m·B\_W) = 0 for every m | R46–R50, the instance outside the Krylov family |
| reduced\_eval\_ne\_zero, carry\_free\_eval\_ne\_zero | Over a field with q elements a nonzero polynomial with all exponents at most q − 1 has a nonzero value; so has a form with one monomial whose exponents are all below q | R51 |
| class\_sums\_vanish | A sum of e exponential terms with distinct bases that vanishes at the shifts 0, …, e − 1 has all coefficients zero | R52, R48 |
| generic\_fail\_count, curve\_fail\_count, exists\_good\_on\_curve | A nonzero polynomial of total degree d vanishes at no more than d·\|S\|^(n−1) points of S^n, the Schwartz–Zippel lemma of Mathlib as a count; in one variable it vanishes at no more than d points of a finite set, so a set larger than the degree holds a point where it does not vanish | The counts after R12: A5(i), A6, A13(3), A16, A17 |
| nonzero\_roots\_le\_width | The nonzero roots of a nonzero polynomial are no more than its degree minus its lowest exponent | R54 |
| conservation\_floor | If every parameter is good for at most g of the objects of a set, some object has at most the proportion g/\|set\| of good parameters | R15, R16, R27: the averaging step |
| kill\_law, card\_killSet, rho\_eq\_finrank\_range | For a linear family over a finite field the parameters that send U into N form a subspace, their number times q^ρ is the number of all parameters, and ρ is the rank of the evaluation map | R1, stated in full |
| kernel\_law\_rel, kernel\_law\_fiber, kernel\_law | The number of parameters whose relative kernel on W modulo N is exactly U equals the sum over the subspaces V between U and W of μ(U, V)·q^(dim Θ − ρ(V)), with μ the Möbius function of the lattice of subspaces | R2, stated in full |
| rho\_krylov\_subspace, krylov\_kill\_law | For the Krylov family the evaluation rank of U is the dimension of U + ZU + … + Z^(m−1)U, and q^(n − that dimension) seeds annihilate U | R1 for the Krylov family, A1(i) |
| krylov\_preservation\_law | The number of seeds whose sketch with m rows is injective on W is the sum over V ≤ W of μ(0, V)·q^(n − dim D\_m(V)), with D\_m(V) = V + ZV + … + Z^(m−1)V | R2 for the Krylov family, A10 |

Not formalized: the closed form of the Möbius function in R2, the variants R4 and R5 of the law, the factorization R7, the pair count R8, the degeneration argument R12, the point counts R14, the conservation laws R15 and R16, the r = 2 floor and the two-sided bound in R22, and R23. These rest on the written proofs in the [Proofs tab](proofs.md) and on the exhaustive tests. So do the law of R26 beyond its two Lean statements, the comparison with extension fields, R27, R28 and three steps of R29: the balance over lines, the use of the pair law and the bounds on p̄. For R30 to R32 the star count, the lift law, the level law, the closed forms and the numerical inequalities of the three-row theorem are not formalized either. For R34 only the identity for the coefficients is formalized, and R35 is not formalized. For R36 only the diminishing gains of a stack and the arithmetic of the price bound are formalized. For R37 only the sum behind the coefficients and its vanishing are formalized. For R38 the evaluation and the non-vanishing of the transform sums are formalized; the Fourier analysis that produces the sums is not. For R39 only two counting identities are formalized. For R41 the value principle for forms of degree at most q and the arithmetic of Serre's bound are formalized; the search is not. For R42 the case split of the transfer step and two counts are formalized, and for R43 two algebraic identities. R40, R44 and R45 are not formalized. For R46 to R50 the recurrence of a sequence u·A^m·v, the identity tests for a sequence and for a class of shifts, the product rule for the Kronecker product and for any finite family, the count of multisets, the step that separates the classes of products, the progression bound with its inequality, the dominance step and the instance outside the Krylov family are formalized. The weight polynomial, the theorem of Skolem, Mahler and Lech, the reduction modulo p in R49, the Schur-function identities, the greedy basis and Strassmann's count are not. For R51 two value statements are formalized for coordinates in F\_q: a nonzero polynomial with all exponents below q has a nonzero value, and so has a form with one such monomial. The Jordan coordinates, the degree bound and the conjugate coordinates are not formalized. For R52 the cancellation criterion is formalized. R53 is not formalized. For R54 the count of the nonzero roots is formalized; the expansion and the two extreme bases are not. The Schwartz–Zippel count after R12 and the averaging step of R15 and R16 are formalized as well. The link between the q-Pascal array of q\_bonferroni and counts of subspaces is classical and is not part of the Lean statement.

Mathlib's prebuilt cache was not reachable from the workspace, so the build jobs, 4,222 for the present 20 files, were compiled from source.

### Theorems added on 16 December 2026

Seventy-six theorems in five new files were added on 16 December 2026, when Kareem Ibrahem asked for everything to be formalized that could be formalized in a sensible time. The files are Paths (15 theorems), Words (24), Periods (10), Signs (22) and Instances (5). They compile with the rest, 4,222 build jobs in all, with no sorry, and each of the 76 depends on no axiom beyond propext, Classical.choice and Quot.sound. The table names the main ones, and THEOREMS.md lists all. In the table o(H) is the number of elements of H.

| Lean theorem | Content | Supports |
| --- | --- | --- |
| path\_card, path\_empty, terminal\_card | For linear maps A and B on a space of dimension d over a field with q elements: the parameters θ with Aθ = Aθ₀ number q^(d − rank A), and a system without solution has none; each value of Bθ that occurs among them comes from q^(d − rank (A; B)) parameters | R92, stated in full for a path given as a linear system |
| terminal\_determined\_iff, terminal\_determined\_iff\_rank | Bθ is the same for all θ with Aθ = Aθ₀ exactly when ker A ≤ ker B, and exactly when rank (A; B) = rank A | R92, the criterion |
| uniform\_loss | If A(S(Av)) = Av for every v, each pair of a value y of A and a vector w of the kernel comes from exactly one v with Av = y and v − S(Av) = w | R17, stated in full as a count |
| stack\_kill\_card | The parameters that every read-out of a finite family annihilates, times q to the rank of the stack of the read-outs, are all parameters | R62, R68 |
| joint\_fiber\_card, card\_inf\_mul\_card\_sup, overlap\_lift | For two homomorphisms on a group every pair of values that occurs comes from as many elements as the pair (0, 0). For subgroups H and K of a commutative group G: o(H ∩ K)·o(HK) = o(H)·o(K) and o(H ∩ K)·o(G) = o(H)·o(K)·\[G : HK\] | R76, R78, R83, R100 |
| index\_inf\_mul\_index\_sup, interface\_card | For homomorphisms φ and ψ on a finite commutative group G: (values of φ)·(values of ψ) = (values of the pair)·\[G : ker φ·ker ψ\] | R80, R83, R100 |
| overlap\_eq, overlap\_lift\_family | For every linear family and subspaces A and B of inputs, with E(A) and E(B) the spaces of functionals of the parameter that vanish on the two kill sets: dim(E(A) ∩ E(B)) + ρ(A + B) = ρ(A) + ρ(B). The parameters that kill both A and B, times the number of all parameters, equal the product of the two numbers of killing parameters times q to that dimension | R77, the overlap and the lift |
| submodular\_card | o(H)·o(K) ≤ o(H ∩ K)·o(L) when H and K lie in a finite subgroup L | R65 |
| words\_vanish\_iff, reach\_pred\_eq\_span, word\_length\_bound\_reach, word\_length\_bound | For linear maps A\_i of a space V, a vector v and a functional u: u(A\_w v) = 0 for every word w exactly when u vanishes on the span L\_∞ of the vectors A\_w v; the words of length at most d − 1 span L\_∞, where d = dim L\_∞; if u(A\_w v) = 0 for the words of length below d, or below dim V, then for every word | R94, the main statement for the function u·A\_w·v |
| box\_test | For square matrices A\_1, …, A\_t of size N over a commutative ring, commuting or not: if u·A\_1^(e\_1)⋯A\_t^(e\_t)·v = 0 for all exponents below N, then for all exponents | R89, the box test |
| lattice\_window, lattice\_fails\_iff | The window of the example is 4^(m\_1) − 2^(m\_2), and it vanishes exactly when m\_2 = 2m\_1 | R89, the example |
| pencil\_det\_linear, pencil\_fail\_twice\_iff | The determinant is linear in t when one column is c + t·c′. For a\_1 ≠ 0 the equations a\_0 + t·a\_1 = 0 and b\_0 + t·b\_1 = 0 have a common solution exactly when a\_0·b\_1 − b\_0·a\_1 = 0 | R91, the first two statements |
| residue\_certificate | An integer sequence on the shifts m ≥ 0 that is periodic modulo p with period L and has no zero residue in one period has no zero | R50, R88 |
| purePower\_window, purePower\_fails\_iff, purePower\_three\_solutions | Over every commutative ring the window of the example is a^(m\_1) + b^(m\_2) − c^(m\_3), and it vanishes exactly when a^(m\_1) + b^(m\_2) = c^(m\_3). 3 + 5 = 2³, 3³ + 5 = 2⁵ and 3 + 5³ = 2⁷ | R98 |
| weakAlt\_diff, expSum\_not\_weakAlt, descartes\_aux | A sequence has r weak sign changes when r + 1 increasing arguments carry values that are alternately ≥ 0 and ≤ 0. The differences of a sequence with r + 1 weak sign changes have r. A sum of exponential terms with positive increasing bases has no more weak sign changes than its coefficients have sign changes | R28, R99, the steps |
| descartes\_zeros, descartes\_no\_zero, signChanges\_lt | Over every linearly ordered field: a sum of the terms c\_d·ξ\_d^m with positive bases ξ\_0, …, ξ\_(D−1) in increasing order and nonzero c\_d vanishes at no more integers m than the c\_d have sign changes. With no sign change it never vanishes. The sign changes are at most D − 1 | R28, R99, the rule of signs at integer arguments |
| expSum\_card\_zeros\_lt, expSum\_zeros\_exhausted | D terms with distinct positive bases and nonzero coefficients vanish at fewer than D integers; if they vanish at D − 1 integers, they vanish at no other | R99; R99 with R46 |
| expSum\_zero\_or\_few\_zeros, expSum\_eq\_zero\_iff, expSum\_parity\_class | With positive bases that may coincide the sum vanishes at every integer or at fewer than D, and at every integer exactly when the combined coefficients vanish. With nonzero bases of both signs each class of shifts modulo 2 fails entirely or at fewer than D shifts | R99, products of both signs |
| dominant\_sign | If the absolute value of b is below that of a, then a(a + b) is positive | R87 |
| quotient\_witness, order\_eight\_witness, power\_reduction, affine\_commutator, affine\_iterate, order\_lift | 1 + ζ = ζ(1 + 1/ζ). If i² = −1 and r² = 2 in a field where 2 ≠ 0, then ((1 + i)/r)⁴ = −1. If ζ has order q·r′, then ζ^(r′) has order q. Two affine maps x ↦ ax + b and x ↦ a′x + b′ commute up to the translation by (a − 1)b′ − (a′ − 1)b. The k-th iterate of x ↦ ax + b is x + (1 + a + … + a^(k−1))((a − 1)x + b). The order of an element of a quotient divides the order of a preimage | R96, steps |
| spaceFilling\_vanishes, f2\_form\_vanishes | Over a field with q elements the form Σ A\_ij·x\_i^q·x\_j with A alternating vanishes at every point. ab(a + b) = 0 in F₂ | R97, step 1 in one direction |
| defect\_three | If g is a combination of P\_1, P\_2 and P\_3, then dim(S + gS) − dim S is at most the sum of the three numbers dim(S + P\_iS) − dim S | R101, step 2 |
| alternating\_three\_det, blowUp\_mul\_inv, blowUp\_isUnit\_det | An alternating 3 × 3 matrix has determinant 0 over every commutative ring. The 6 × 6 matrix of the blow-up by I, E₁₂ and E₂₁ has an inverse with integer entries, written out | R61 |
| return\_shared\_count, return\_fresh\_count | In a field with q elements a^k = 1 has gcd(q − 1, k) solutions, for k ≥ 1. In a finite commutative group G the k-tuples with product 1 number o(G)^(k−1) | R79 |

What these theorems leave to the written proofs. The Lean statements about windows are statements about the function u·A·v. The identity Δ = ω\_S·A·ω\_W through compound matrices, which rests on the Cauchy–Binet formula, is not formalized, and neither is the expansion of Δ\_W as a sum of exponential terms. So for R28, R89, R91, R94, R98 and R99 the step from a sketch and a subspace to the Lean statement is the written one. For R92 the reduction of a path of a program to a linear system, the form of the criterion with row spaces and the statements on zero tests are not formalized. For R99 the sharpness for one row and the rule for real arguments are not formalized; the Lean proof of the rule at integer arguments uses differences where the written proof uses Rolle's theorem, and the [Proofs tab](proofs.md) gives the argument. For R96 the argument with the Galois group and the tables of L(N) and W(n) are not formalized; for R97, steps 2 to 4 and the converse of step 1; for R100, the invariant factors; for R101, step 1 and the two cited theorems; for R61, the Hall bound. For R80 and R83 the duality between the subgroups of a finite abelian group and those of its character group is not formalized, so the Lean statements speak of kernels and indices. Mathlib's analysis library was not compiled in the workspace, so no statement about real arguments was attempted.

## Status of every claim

Each claim is classical, re-derived, derived here, a counterexample, an observation, a conjecture or conditional on a hypothesis; none is left unclassified. The table covers R1 to R54. The results R55 to R83, added on 13 December 2026, are classified in the Status paragraphs of the four sections that add them. The results R84 to R91, added on 15 December 2026, are classified in the Status paragraph of their section. The results R92 to R95, added the same day, are classified in the Status paragraph of theirs. So are R96 to R101. "Re-derived" means proved here as a case of a theorem of this report; the [Theorem index tab](theorem-index.md) names the proof and the Lean reference. "Derived here" means proved in this report and absent from list A of the AARD known values. It is not a claim of novelty: the literature search of 11 December 2026 found published work that contains or anticipates fifteen of the results, the rows concerned name it, and the search was not exhaustive (Related work; [Referee review tab](referee-review.md)). "Lean" names Lean theorems that state the result or check steps of its proof; the Formal verification section says which. "Test" means enumeration over the parameters given in the Tests section. Claude wrote the proofs; no mathematician has reviewed them independently.

| Claim | Class | Basis |
| --- | --- | --- |
| P1, R1 kill law | Classical identity | Lean (stated in full, file Family) |
| P2, Möbius function of the subspace lattice | Classical identity | B5 of the known values |
| R2 exact kernel law | Classical in kind (critical theorem); stated here for any linear family and relative kernels. On the whole space the terms can be grouped by published counts of subspaces (Bender and others 1992; Ram 2026) | Proof, Lean (stated in full, file Family), tests E1 and E46 |
| R3 first moment, equality criterion, sandwich | Derived here | Proof, Lean core, test |
| R4 weight-enumerator law for biased seeds | Classical identity (MacWilliams) in a new setting | Proof, test E7 |
| R5 injectivity law modulo N | Derived here | Proof, test E8 |
| R6 strength: uniform law up to dimension ℓ; ℓ·n parameters needed | Classical theory of rank-metric designs, new application | Proof, test E11 |
| R7 factorization of the Krylov sketch | Re-derivation; suggested by the notation of A19(iv) | Proof, test E2 |
| R8 pair count | Derived here; re-derives A19(i), (iii), A22, A27 | Proof, tests E2, E6 |
| R9 duality in index form, any Frobenius algebra | Derived here; A19(iv) is a case | Lean, tests E2, E9 |
| R10 A23 and A24 for semifields | Derived here; families with bijective evaluation maps are the spread sets of finite geometry | Lean, test E10 |
| R11 Plücker reading | Classical identity (Cauchy–Binet) | B3 |
| R12 degeneration proof of A4 | New proof of a known value | Proof, test E14 |
| R13 capacity | Re-derivation of A5(ii), A12(2) | Proof |
| R14 Lang–Weil reading | Classical theorem applied | Citation |
| R14 table for k = 2 | Derived here | Proof, test E18 |
| R15 conservation and minimax value κ for sketches | Derived here by the count of complements; the minimax reading is Yao's principle (1977). Same argument as A25 | Proof, test E12 |
| R16 conservation for flags; A9 as the limit of the floor | Derived here | Proof, test E20 |
| R17 uniform loss | Re-derivation of A26(b) | Proof, Lean (uniform\_loss, stated in full as a count) |
| R18 kill events correlate positively | Derived here | Lean |
| R19 both signs occur for injectivity events | Counterexample | Test E13 |
| R20 independence across primary components | Derived here | Proof, test E13 |
| R21 two-sided equivalence | Re-derivation of A15(iv) | Lean, test E5 |
| R21 rank additivity | Classical identity (Guttman) | Citation, test E5 |
| R21 exact probe law | Derived here; the probe is the test of Freivalds (1979). Sharpens A15(vi) | Proof, test E5 |
| R22 flag bound r/q; floor for r = 2; two-sided bound; law of P\_1 | Derived here; the two-sided bound sharpens A8(ii) | Proofs, Lean core, tests E3, E16 |
| R22 benchmark is not a floor for r ≥ 3 | Counterexample | Tests E3b, E16 |
| R23 simultaneous readout law | Derived here; A2(5) is a case | Proof, test E4 |
| The 21 instances in the obstruction table | Counterexamples | Tests E5, E7, E9, E16, E17, E21, E26, E29, E32, E37, E38, E40, E41, E43 and E44 |
| Truncation had the largest worst case among five readouts (q = 2, n = 6, k = 3) | Experimental observation, sampled subspaces | Test E22 |
| R24 three cut ranks and the Hall bound | Classical in kind (flattening ranks; the bound h is known as the noncommutative rank), applied here to preservation | Proof, Lean (rank\_le\_hall), test E26 |
| R24 strict instances: the F₂ instance and the alternating matrices | Counterexamples | Test E26 |
| R25 no merged invariant | Derived here. That no easily computed invariant decides existence agrees with the NP-completeness result of Buss, Frandsen and Shallit (1999) | Lean, test E26 |
| R26 stacking law, recoverability, rows against seeds, stack against extension field | On the whole space the law is known (Brent, Gao and Lauder 2003; Chen and Tseng 2013; Ram 2026), and stacking is the blocking of the block Wiedemann method. Derived here: the law on a proper subspace and for relative kernels, and recoverability | Proof, Lean core, test E27 |
| R27 conservation for pairs; signs for uniform full-rank sketches | Derived here; the count of the common complements of two subspaces is Theorem 2.2 of Gruica and Ravagnani (2022). The averaging device is that of the preprint's Section 11.1.1 | Proof, test E28 |
| R28 windows as a Krylov sequence in the exterior power; sign-variation bound | Classical identities (Cauchy–Binet; Descartes' rule in Laguerre's form) in a new setting; A29(i), (ii) and A31(iii) are cases | Proof, Lean (the rule of signs at integer arguments, file Signs), test E30 |
| R29 signs of the mean covariance for two-row Krylov sketches, Z without eigenvalue in F\_q; exact formulas | Derived here; the derivation is Kareem Ibrahem's for irreducible χ, checked and extended here | Proof, Lean for the combinatorial steps, test E31 |
| Signs of R27 on average when χ has a factor of degree below k | Experimental observation, five matrices; the values themselves are exact by R32 | Tests E31, E34 |
| R30 star law, extension rule and pencil rule, for every matrix | Classical geometry of complements and of the Plücker embedding, restated for sketches | Proof, Lean for the extension and pencil rules, test E32 |
| R31 lift law and its factorization, for every sketch distribution | Derived here from R27 and R30 | Proof, test E33 |
| R32 level law, for every sketch distribution | Derived here; the levels are the eigenspaces of the Grassmann scheme (Delsarte 1976), and the inversion is the q-binomial form of P2 | Proof, test E34 |
| R32 closed forms for irreducible χ and any number of rows | Derived here; uses B21 | Proof, test E34 |
| R32 signs for three rows | Derived here, proved; for nonzero seeds with q = 2, n = 6 by enumeration of all 14 classes | Proof, Lean for the shadow bound and the sign step, test E34 |
| R32 signs for four or more rows, irreducible χ | Proved by exact evaluation of the closed form in every case with q ≤ 16, k ≤ 8 and 2k ≤ n ≤ 2k + 12; conjecture in general | Test E34 |
| R33 three anchors of the risk map | Classical identities: uniform matrices, the count of nonsingular Hankel matrices, units of F\_q\[t\]/(μ) | Proof, test E35 |
| R33 shares of variance explained by position and by one neighbour | Exact computation, seven families | Test E35 |
| R34 the preservation probabilities determine the kernel law, for every distribution | Statement and proof by Kareem Ibrahem, checked here. The uniqueness is classical (oppositeness in buildings); the product form of the inverse is derived here and was not looked for in the literature | Proof, Lean for the coefficients, test E36 |
| R34 the marginals fix the joint law; criterion for realizable maps | Derived here | Proof, test E36 |
| R34 the spectrum of the matrix; the recovery is stable | Classical spectrum (Brouwer 2010; Glasby, Ihringer and Mattheus 2023); the stability bound is an immediate consequence | Sources, test E36 |
| R35 failing shifts for integer data are computable, and bounded in the nondegenerate case | Conditional on Hypothesis S: A32(a) and (b) of the AARD known values, derived here from R28 and the hypothesis | Conditional proof |
| R35 finite certificate for every window; simultaneous preservation at one shift is decidable; one prime above ψ(N) excludes periodic failure | The first is conditional on Hypothesis S. The second and the third hold without it, by R46 and R49 | Proof |
| R35 a progression of failing shifts has modulus at least (p^n − 1)/F when χ is primitive modulo p | Derived here from A30(iii); needs no hypothesis | Proof, test E37 |
| R35 real spectrum: whole parity classes and at most N − 1 further failing shifts in each class | Classical rule of signs in a new setting; extends R28; needs no hypothesis | Proof, test E37 |
| R36 least size d\* and least cost C\* of a recovering stack: a minimum-cost cover of a polymatroid, with optimal sets of at most k members | Definitions by Kareem Ibrahem; the structure is derived here from R26 | Proof, Lean (diminishing gains), test E38 |
| R36 price bound; greedy choice within 1 + 1/2 + … + 1/g of the optimum | Price bound: derived here. Greedy bound: classical (Wolsey 1982) in a new setting | Proof, Lean (arithmetic of the price bound), Sources, test E38 |
| R36 rank one: greedy choice is exact; rank two: d\* = k − ν; rank three contains exact cover by 3-sets | Classical facts in a new setting: cheapest basis of a matroid, a Gallai-type identity for matroid matchings, NP-completeness of exact cover | Proof, Sources, test E38 |
| R36 linear families priced by class: C\* from the Möbius sum; number of cheapest stacks; mean length of random stacking | Derived here from R26 | Proof, test E38 |
| R36 Krylov sketches with n rows on the whole space: d\* is the number of invariant factors | Classical: the least number of generators of a module over F\[t\] | Proof, test E38 |
| R37 the kernel law of every rank from the preservation probabilities of every dimension up to k | Procedure by Kareem Ibrahem, proved and checked here: the system is block triangular and R34 inverts each diagonal block | Proof, test E39 |
| R37 closed form of the inverse; what each level sees; one-to-one; criterion for realizable families | Derived here. For k = n the factorization is the classical one for meet matrices (Lindström 1969; Wilf 1968); a short search found no earlier statement of the closed form | Proof, Lean for the coefficients, test E39 |
| R37 subtraction by stars; the defect of the star law equals Pr\[T preserved and rank S < k\]; rank law from the level sums | Derived here | Proof, test E39 |
| R37 stacks of independent sketches of any distribution: product rule, the law of R26, expected length, criterion by lines | Derived here; the product rule for m is immediate | Proof; test E39 for stacks of two and three |
| R37 stability: the bound A from exact row and column sums, below 84 in every case | Derived here; the norm inequality is classical | Proof; exact values in 952 cases, test E39 |
| R37 measured amplification between 1.02 and 1.71 | Computation in floating point, 33 cases | Test E39 |
| R38 the marginals of the relative kernels do not determine the law of T: the even and the odd elements of GL₂(F₂) | Counterexample by Kareem Ibrahem, checked here by enumeration | Proof, test E40 |
| R38 extent of the obstruction: the family has rank Σ\_r \[m,r\]\[n,r\]; it determines the law exactly for q = 2 and min(m, n) = 1; a fixed matrix is determined up to a scalar | Derived here | Proof, test E40 |
| R38 the probabilities Pr\[T − A injective\] determine the law of T for m ≥ n; the transform in sum and product form | Statement and derivation by Kareem Ibrahem, checked here. The transform is classical: an eigenvalue of the bilinear forms scheme (Delsarte 1978), and for m = n the spectrum of the unitary Cayley graph of the matrix ring (Chen and Huang 2022) | Proof, Lean for the sum and its non-vanishing, test E40 |
| R38 inverse kernel g(rank(A − B)); q^(mn) − 1 shifts are needed; stability with the constant q^(−C(n,2)) | Derived here | Proof, test E40 |
| R38 every rank event determines the law; the transform of the rank level k is q^C(k,2) times a unit modulo q | The eigenvalues are classical (Delsarte 1978; Huang and Zhang 2022), and that none vanishes is Theorem 6.1 of Chihara and Stanton (1990), in the parameter ranges treated there. Derived here: the congruence modulo q for every m and n, and the statement for sets of ranks | Proof, Lean for the congruence, test E40 |
| R38 shifts as intersections of graphs; the graphs as a determining set of test subspaces for kernels in one chart | Derived here | Proof, test E40 |
| R38 seed shifts in a linear family: determined when the members on W are all maps once each, never when a nonzero seed kills W | Derived here; the cases in between are computed, not characterized | Proof; test E40 on 12 Krylov families |
| R39 the kernels of Krylov sketches form the orbit of K₀; the cyclic system on the orbit of U₀; the criterion gcd(F, X^L − 1) = 1 | Construction and criterion by Kareem Ibrahem, checked here. The criterion for a cyclic system is classical | Proof, test E41 |
| R39 exact test by cyclotomic factors; F(1) = q^(n−1); the transform of f through partial character sums | Derived here | Proof, Lean for two counting identities, test E41 (the formula in floating point) |
| R39 always invertible for k = 1 and k = n − 1 | Classical: the points outside a hyperplane form a difference set; proved again in the [Proofs tab](proofs.md) | Proof, test E41 |
| R39 the criterion fails for (q, n, k) = (3, 4, 2) and (7, 4, 2) at Φ₂₀, and holds in the other 1,268 systems computed | Exact computation; the polynomials are sampled for the larger fields | Test E41 |
| R39 several orbits: the gcd criterion; all k-subspaces suffice; two orbits repair the failing case | Derived here from R34; the repair is computed for one polynomial over F₃ and one over F₇ | Proof, test E41 |
| R40 component rule: 1 + e rational absolutely irreducible components for W not invariant; Pr\[fail\] = (1 + e)/q + O(q^(−3/2)) | Derived here from R7 and the Lang–Weil estimate, in the explicit form of Cafure and Matera (2006, Theorem 5.2) | Proof, tests E23 and E42 |
| R41 every seed can fail only for k ≥ q + 1, and for q ≥ 3 only for q + 1 ≤ k ≤ n − 2; the two failing families over F₂ when t²(t + 1)² divides χ; no pencil for q ≥ 3 | Derived here from R12, the values of forms on F\_q^n and R40 | Proof, Lean (the value principle), test E42 |
| R41 at most k q^(n−1) − (k − 1) q^(n−2) failing seeds for k ≤ q | Classical (Serre's bound), applied to f\_W | Test E42 on 1,394,433 subspaces |
| R41 over F₂ every seed fails on some W only when t²(t + 1)² divides χ; no total failure over F₃ and F₅ for n ≤ 8 | Experimentally supported: exhaustive for n ≤ 8, and for F₃ also n = 9 with k = 4 and 5 | Tests E42 and X42 |
| R42 stacked Krylov sketches with k₁, …, k\_d rows are invertible for some seeds exactly when (k\_i) is majorized by the degrees of the invariant factors; d\* = max(t, ⌈n/k⌉) on the whole space | Classical in control theory (Rosenbrock's theorem); proved here for every field with an explicit transfer step | Proof, Lean (three steps), test E42 |
| R42 the Hall bound on subspaces is attained for nonderogatory Z when dk ≥ n or dk ≤ q, and for diagonalizable Z | Derived here from R41 and the matroid intersection theorem. For equal row counts on the whole space the criterion is known (Knüppel and Nielsen 2003, as quoted by Aggarwal and Ram 2022b) | Proof, test E42 |
| R42 the Hall bound is attained by Krylov stacks for every Z over a large field | Conjecture; reached in all 22,380 cases tried | Test E42 |
| R43 reflection identity; factorization of the orbit transform; the same failing characters for k and n − k; the criterion for a second orbit | The reflection identity is the functional equation of the L-function of an even character (Keating and Rudnick 2014). Derived here from R39 and R9: the factorization of the orbit transform and the criterion | Proof, Lean (two identities), test E42 |
| R43 for n = 4 the criterion fails on some orbits of planes for q = 3, 7, 17 and 23, at characters of order 15 or 20; no character has A\_k = A\_(k+1) = 0 | Experimentally supported | Tests E42 and X42 |
| R44 the failing windows are the coset inside the quotient set of V by C; bound for their number in a period | Derived here from R39, R43 and counting | Proof, test E42 |
| R45 transform of the set of good seeds as a restricted Möbius sum; the lowest-term test is sufficient | Derived here from R38, R1 and R2 | Proof, test E42 |
| R45 the lowest-term test is exact | Experimentally supported: it certifies all 686 determined subspaces in eight families and no other | Test E42 |
| R46 the product of window sequences is a sequence of the same kind; some window preserves every W\_j exactly when one of the first H windows does; for invertible Z every run of H windows then contains one | Proposed by Kareem Ibrahem, proved and checked here; needs no hypothesis. The identity test for a linear recurrence and the recurrence of a product of sequences (Zierler and Mills 1973) are classical | Proof, Lean (the product rule and the identity tests), test E43 |
| R46 zero divisors: for Z = diag(1, −1) each of two lines is preserved by every second window and no window preserves both | Counterexample | Proof, test E43 |
| R46 covering criterion in characteristic zero; otherwise the preserving windows have density at least 1/L | Derived here from R48 | Proof, test E43 |
| R47 the order of the product is at most C(N + t − 1, t) for t subspaces of one dimension | Proposed by Kareem Ibrahem, proved here; not sharp | Proof, Lean (the count of multisets), test E43 |
| R47 the order is at most the number H of weights, for every Z over every field; H ≤ box number ≤ C(N + t − 1, t) ≤ N^t; the weights are the vectors majorized by the conjugate partition | Derived here. The description of the weights is the Gale–Ryser theorem; the box number is the classical dimension of the forms of degree t on the Grassmannian (Hodge 1943) | Proof, Sources, test E43 |
| R47 the order is H for generic data; for diagonalizable Z it is at most the number of distinct λ^c | Derived here. That the order equals the number of distinct values in the 24 cases with relations is an observation | Proof, test E43 |
| R48 in characteristic zero the failing shifts from n on are whole classes modulo L and a finite set; the classes are found by identity tests on N terms | Classical (Skolem–Mahler–Lech; Berstel and Mignotte 1976), applied to the window sequence. The use of L in the place of ψ(N) was proposed by Kareem Ibrahem; needs no hypothesis | Proof with the Skolem–Mahler–Lech theorem cited (Sources), Lean (the identity test on a class), test E43 |
| R48 L divides w for every k; w divides the gcd G of the numbers p^f − 1; ψ\*(N) = lcm{r : φ(r) ≤ N(N − 1)} is a period for every integer recurrence of order N, so the function ψ of Hypothesis S exists unconditionally | Derived here; the reduction of roots of unity modulo an unramified prime is classical | Proof, test E43 |
| R48 for Z with distinct eigenvalues the subspaces that fail on a whole class form a linear section of the Grassmannian | Derived here | Proof, test E43 |
| R49 χ primitive modulo p: the products are distinct, and a root of unity among their quotients has order at least (p^n − 1)/F; if a multiple G of w is below this, E(W) is finite for every nonzero seed and every W | Combination proposed by Kareem Ibrahem; proved here without Hypothesis S and without a condition on the seed modulo p | Proof, Lean (the progression bound and its inequality), test E43 |
| R49 the bound (p^n − 1)/F is attained for n = 2 and p = 2, 3, 5 | Exact computation, three polynomials | Test E43 |
| R50 coefficients c\_I = V(λ\_I)·σ\_I·Ω\_I; the support is the set of bases of a matroid; Schur-function form for companion matrices | Classical identities (Cauchy–Binet, Jacobi–Trudi, the quotient of alternants B2) in a new setting | Proof, test E43 |
| R50 a dominant product gives an explicit last failing shift; for invertible Z with eigenvalues of pairwise distinct absolute values this holds for every W and every cyclic seed, so A32(a) and (b) hold there without Hypothesis S | Derived here. The greedy basis is Gale's theorem (1968); that a recurrence with a dominant root can be solved is known (Sources) | Proof, Lean (the dominance step), Sources, test E43 |
| R50 residues modulo p over one period exclude every failing shift; a p-adic count bounds the failing shifts in each class modulo the order of Z modulo p | Classical methods (reduction modulo p; Strassmann's theorem) applied to the window sequence | Proof, with Strassmann's theorem proved in the [Proofs tab](proofs.md); test E43 |
| R50 for invertible Z no quotient of two products is a root of unity exactly when the characteristic polynomial of the G-th power of the compound is squarefree | Derived here | Proof, test E43 |
| R50 reach of the certificates: residues settle 98 of 136 instances without failing shift; the p-adic count is complete in 50 of 72 planted instances and for Berstel's sequence | Experimentally supported | Test E43 |
| R46 to R48 for the windows S·M^m of any sketch S and any matrix M; coefficients Ω\_I(S)·Ω\_I(W) on the common bases of two matroids | Derived here: the proofs use only the form ω\_S·A^m·ω\_W | Proof, Lean (the identity tests are stated for any u, A, v), test E43 |
| Outside the Krylov family a sketch can preserve no window although the eigenvalues have distinct absolute values: M = diag(8, 4, 2, 1) | Counterexample | Lean, test E43 |
| R51 carry principle: a combination of the minors that vanishes on F\_q^n has an exponent ≥ q in every monomial; the minors are independent as functions if k ≤ q or ov(χ) ≤ 1 | Derived here from R50, A4 and R41. The two value statements are classical (reduced polynomials; the Combinatorial Nullstellensatz) | Proof, Lean (the value statements, for coordinates in F\_q), test E44 |
| R51 every seed can fail only if k ≥ q + 1 and ov(χ) ≥ 2; never for a squarefree χ | Derived here; it narrows open question 2 | Proof, test E44 |
| R51 any q − 1 subspaces share a good seed when χ is squarefree; a run of H seeds α^m serves every such family when χ is primitive | Derived here, with R46 and R47. For unrestricted sketches, q subspaces of one dimension always have a common complement (Tingley 1991) | Proof, test E44 |
| R51 with q subspaces a common good seed can be missing: three subspaces over F₃, two over F₂ | Counterexample | Test E44 |
| R51 dependent minors occur in 98 of 260 admissible pairs (χ, k) over F₂ and in 3 of 75 over F₃, so ov(χ) ≥ 2 is not sufficient | Exact computation | Test E44 |
| R52 W fails at every window exactly when the coefficients cancel inside every class of equal products; the failing cosets over F\_q in terms of W | Derived here from R48 and R50 with the field model of R39; the Vandermonde step is classical | Proof, Lean (the cancellation criterion), test E44 |
| R52 for χ = t⁶ + t³ + 1 over F₂ the planes that fail on a whole coset are the 21 lines over F₄, each on 2 of the 7 cosets | Exact computation; that such a plane is a line over F₄ is proved | Proof, test E44 |
| R53 the minors of a stack of Krylov sketches as sums over ordered partitions, nonzero for generic seeds; the dominant product for stacks | Derived here from R50; the expansion is Laplace's | Proof, test E44 |
| R54 the family G·diag(α^(e\_j)): the determinant is a nonzero polynomial whose extreme terms are the two greedy bases, and at most width(W) ≤ k(n − k) nonzero parameters fail | The bound for any weights and any G with nonzero minors is Lemma 3.10 of Forbes, Saptharishi and Shpilka (2014), with the same expansion; Theorem 4.1 of Forbes and Shpilka (B24) is the case e\_j = j. Derived here: the bound by the width of each subspace | Proof, Lean (the root count), tests E45 and E46 |
| R54 several subspaces fail for at most the sum of the widths; a Krylov sketch with the eigenvalues γ^(e\_j) has at most width(W) failing shifts in a period, although products coincide | Derived here from R28 and R50 | Proof, test E45 |
| R54 strong form and more rows: the rank losses add up to at most the width; a sketch with t rows fails for at most ⌊width/(t − k + 1)⌋ of the seeds spaced t − k + 1 apart | Known for e\_j = j (Forbes and Guruswami 2015, Corollary 6.3 and Theorem 2.8); proved here with the width of each subspace | Proof, test E46 |
| R26 on the whole space against Theorem 5 of Brent, Gao and Lauder and the counts of splitting subspaces; the counts of subspaces by profile; the stack law as a sum over partitions; R2 in a second implementation | Comparison with published formulas and between two implementations, exact | Test E46 |
| R54 over an ordered field the positive failing parameters are at most the sign changes of the coefficients, and none fails when the Plücker coordinates have one sign | Classical rule of signs in a new setting; the statement of R28 for this family | Proof, test E45 |
| R54 the minors of T\_k(u) are Schur functions: with n factors they are all nonzero exactly when the order of γ is at least 2n − k, with k factors whenever it is at least n; the sketch of the shift with the seeds (u\_j·α^j) fails for at most k(n − k) nonzero α | Two variants of A37, from the Jacobi–Trudi identity and the principal specialization (B23); the transcription has not been compared with Section 11 of the paper. The count is derived here | Proof with B23 cited, tests E29 and E45 |
| The counts after R12 and the averaging step of the conservation laws as Lean theorems | Classical: the Schwartz–Zippel lemma and the root count of Mathlib restated as counts; double counting | Lean (file Generic) |
| Use of the general theorems in the literature: arXiv records that name them and Crossref citations of their source papers, 10 December 2026 | Measured counts; lower bounds of two kinds, with the limits stated in the [General theorems tab](general-theorems.md) | [General theorems tab](general-theorems.md) |
| A37 as transcribed fails when γ has order n to 2n − 2 | Counterexample to the transcription | Test E29 |
| Spectral points beyond the cut ranks exist over every field | Claim of an unreviewed preprint; not used | The preprint, Theorem 1.1 |

## Open questions

Seventeen questions are left open by this analysis.

1. **The second term of the component rule.** R40 proves the rule Pr\[fail on W\] = (1 + e)/q + O(q^(−3/2)). In every case computed the error is at most 3/q². Whether the error is O(q^(−2)) for every Z and W, or a term of order q^(−3/2) can occur, is open. R93 settles this: the error is at most k⁴/q² for every q, every Z and every W that is not invariant, and no term of order q^(−3/2) occurs. What remains open is the coefficient of q^(−2), which depends on the position of W and lies between −2.93 and 2.72 in test E60.
2. **Total failure for q ≥ 3.** By R41 every seed can fail on a subspace only when q + 1 ≤ k ≤ n − 2. The exact search finds no case over F₃ for n ≤ 8, nor for n = 9 with k = 4 or 5, and none over F₅ for n ≤ 8. Whether one exists for some q ≥ 3 is open. A proof proposed on 13 December 2026 that it needs k ≥ q + 2 starts from the vanishing ideal of the rational points: for k = q + 1 the form f\_W would be a combination of the binomials x\_i^q x\_j − x\_i x\_j^q, given by an alternating matrix. The case of rank two can be excluded with R40. The case of rank four or more is not settled, so the statement stays open. R97 now proves it: for q ≥ 3 every seed can fail only when q + 2 ≤ k ≤ n − 2, so over F₃ never for k = 4. Whether it can happen at all for q ≥ 3 stays open. Over F₂ it is proved that every seed fails on some subspace when t²(t + 1)² divides χ; that this condition is necessary is computed for n ≤ 8 only. By R51 every seed can fail only if ov(χ) ≥ 2, so never for a squarefree χ; over F₃ with n = 6 only the three products of two cubes of linear factors have dependent minors at all.
3. **Worst rank profile.** For r ≥ 3 the worst flag lies between the benchmark 1 − (1 − 1/q)^r and r/q. For q = 5, n = 4, r = 3 it is 0.4944 against 0.4880 and 0.6. The exact worst case is not known.
4. **A rank function for two seeds.** The two-sided minors are bilinear in the pair of seeds, so R1 does not apply and no analogue of ρ is known that gives their exact law beyond P\_1. R58 now gives the exact law as a sum over intermediate images, and R66 its first moment; a single rank function is still not known. R75 carries the sum to any number of stages.
5. **Windows.** For irreducible, non-primitive χ the windows of one sequence run over a coset of a proper subgroup of K\*. Which pairs (W, s) fail on a whole coset is not characterized. Over the integers R35 computes the failing shifts of each instance under Hypothesis S, for which Lean proofs were posted in December 2026 (addition of 15 December 2026). Without it, R48 describes the pairs (W, s) that fail on a whole class of shifts: for Z with distinct eigenvalues they form a linear section of the Grassmannian. The isolated failing shifts are not described in terms of W and s. Finding them is the Skolem problem (A32(c)), and R50 settles it only where one of its certificates applies. R44 describes the failing cosets as those inside the quotient set of V by C and bounds the failing windows in a coset. R52 gives their equations in terms of W: the coefficients cancel inside every class of equal products, and for χ = t⁶ + t³ + 1 the failing planes are the lines over F₄. The solutions for a general χ are not described.
6. Dependence by distance for four or more rows, and for small factors. The signs of R27 are proved for two rows (R29) and for three rows (R32). For irreducible χ and four to eight rows they hold in every case evaluated (q ≤ 16, n ≤ 2k + 12), without a general proof. When χ has a factor of degree below k the level-1 variance w\_1 is not 0, and the five matrices tested keep the signs.
7. Invariants beyond the cut ranks. No invariant of the asymptotic-spectrum type other than ρ, ι and σ was found to constrain a preservation law. The Euclidean prices of the tensor-spectrum preprint would be candidates if its main theorem holds.
8. Fewer probabilities. R34 uses the preservation probabilities of all k-subspaces. For a Krylov family the kernel law is carried by at most q^n kernels, so some set of at most q^n subspaces already determines it, because the columns of an invertible matrix are independent; no explicit description of such a set is known here. R38 gives one when every kernel avoids a fixed k-subspace E and n ≤ 2k: the q^(k(n−k)) complements of E, which have dimension n − k. For irreducible χ, R39 gives the orbit of U₀ whenever its gcd criterion holds. R43 turns the criterion into A\_k² ≠ A\_(k−1)A\_(k+1) and identifies the failing cases for n = 4. Which fields and character orders fail (orders 15 and 20 for q ≤ 23), and whether A\_k and A\_(k+1) can vanish at one character, is open.
9. **Cost of recovery.** For members of rank two with unequal costs no formula for C\* is known here. For Krylov sketches with k rows R42 gives d\* = max(t, ⌈n/k⌉) on the whole space. On a subspace the Hall bound of R42 is attained for nonderogatory Z when dk ≥ n or dk ≤ q, and for diagonalizable Z; whether it is attained for every Z is open.
10. **Stability constant.** The bound A of R37 reaches 4.77 for q = 2 in the cases computed. The measured amplification never exceeds 1.71, its value for q = 2 and n = k = 2, and falls toward 1 as the space grows. Whether 1.71 bounds every case is open.
11. **Seed shifts in a family.** R38 settles two cases: the shifted seed probabilities determine the seed law when the members on W are all linear maps once each, and never when a nonzero seed kills W. In between the answer depends on W, for example 576 of 1,332 three-dimensional W for Krylov sketches with q = 2, n = 6 and k = 3. R45 gives the transform as a restricted Möbius sum and a lowest-term test that is exact in the eight families computed. Whether that test is exact in general is open. For the finer observable, the law of the restricted member, R63 gives the criterion: the frequencies of the tests must cover the dual of the parameter space. When they do not, R69 says which expectations are still determined: those whose transform vanishes at the frequencies that are missed.
12. **Bounded interface in a family.** By R82 a family within distance d of a family of all maps into a subspace has overlaps at most 2d on independent inputs, and overlaps 0 force distance 0. Whether overlaps at most c force a distance bounded by a function of c alone, at least when the inputs have dimension well above c, is open. The symmetric matrices show that such a bound cannot be below 2c, and for inputs of dimension 2 the distance reaches 3 with c = 1. R101 gives a bound in terms of c and q, from two cited theorems. A bound in terms of c alone stays open.
13. **The universal period beyond order 6.** R85 gives the least period for the orders up to 6. For order 7 it lies between 2520 and 720720. Whether the set of R85 is described for every n by the sum of the prime powers of the cyclic factors was checked for n ≤ 6 only. R96 settles the first part: the least universal period of order N is the least common multiple of the m with φ(m) ≤ N, so 2520 for order 7, and W(n) is known for every n. The description of the whole set of R85 is a case of an open conjecture on abelian quotients of permutation groups (R96). Open here: the least period that serves every window with 2 ≤ k ≤ n − 2 rows.
14. **A last failing shift for several dominant products.** R90 names the spectra with two or three dominant products, for which classical results are effective. An explicit last failing shift needs explicit constants for linear forms in logarithms and was not computed. For Z that is not diagonalizable the sign question of R87 was not worked out. For real spectra R99 bounds the number of failing shifts by sign changes; it says how many there are, not where the last one lies.
15. **Residue certificates.** In test E56 every instance without a zero at an integer shift has a residue certificate. Whether this holds for every window sequence is the Skolem conjecture for these sequences. For an instance with a zero at a negative shift the Report has only the dominant product and the p-adic count of R50. The method of Bertók and Hajdu quoted in R98 is the same residue method for several exponents, and it too rests on a conjecture of the kind of Skolem's.
16. **Several multipliers.** R89 gives the tests and quotes the structure of the failing exponents. Which pairs of a sketch and a subspace fail along a lattice direction, the analogue of the linear section of R48, and an effective bound for the finite part were not worked out. By R98 the finite part is effective when at most three characters occur, and uniform counts are known for the failures at which no proper part of the sum vanishes. The lattice directions are still not described.
17. **Words in several multipliers.** By R94 a shortest preserving word has length at most N − 1. The bound is attained for k = 1, for n = 4 and n = 5 with k = 2 by maps of the coordinates, and for one Krylov sequence with n = 4 and k = 2 under the condition of R95. Whether it is attained for every n and k, and which condition on χ takes the place of the one in R95, is open. Whether some word fails is undecidable for integer multipliers in general (R94); the sets of multipliers for which it is decidable were not examined beyond the commuting diagonalizable ones of R89.

## Sources

The classical facts used are cited below. Every proof in the [Proofs tab](proofs.md) is self-contained except for the Lang–Weil estimate in R14 and R40, Serre's bound in R41, the matroid intersection theorem in R42, the two Gauss-sum facts in R43, the count of nonsingular Hankel matrices in R33, the Gale–Ryser theorem and Hodge's basis of standard monomials in R47, the theorem of Skolem, Mahler and Lech in R48, two standard facts on unramified primes in R48 and R49, and the Jacobi–Trudi identity and the principal specialization in R54. R35 is conditional on Hypothesis S. Gale's theorem and Strassmann's theorem, used in R50 and R54, are proved in the [Proofs tab](proofs.md). Each paper was matched to its registry record. Four of the theorems used without proof were read for this revision in their source or in a full exposition: the estimate of Cafure and Matera, Serre's bound, Strassmann's theorem and the theorem of Skolem, Mahler and Lech; the entries say how. The papers found by the literature search of 11 December 2026 are cited in the Related work section, and the [Referee review tab](referee-review.md) says what each contains and how it was read. Every other paper below is marked where it was not read in full.

- The AARD known values, compiled 8 December 2026: the source of every A-numbered and B-numbered statement. A32(a) and (b) are derived in R35 from Hypothesis S, item C0 of list C. When the known values were compiled the hypothesis was an assumption without a proof. It implies that the Skolem problem for integer sequences is decidable, which was open in the reviewed literature, and every result that uses it is marked conditional, as the known values require for list C. Nothing else from list C is used. List C comes from the archive statements\_only.tar.gz, published by Levent Alpöge on 7 December 2026 on his site alpo.ge. Lean proofs of its 41 statements were posted and independently checked from 12 to 14 December 2026; the addition of 15 December 2026 gives the record.
- [Delsarte 1978](https://doi.org/10.1016/0097-3165%2878%2990015-8) (not read in full): rank-metric codes as designs and their Singleton-type bound, the classical setting of R6. The transforms of the rank indicators in R38 are the eigenvalues of its association scheme of bilinear forms; they are derived again in the [Proofs tab](proofs.md).
- [Gorla, Jurrius, López and Ravagnani 2019](https://doi.org/10.1007/s10801-019-00889-4) (not read in full) and [Alfarano and Byrne 2023](https://arxiv.org/abs/2305.07567v2) (not read in full): rank-metric codes, q-polymatroids and a critical theorem for them, the general theory of which R2 is an instance.
- [MacWilliams 1963](https://doi.org/10.1002/j.1538-7305.1963.tb04003.x) (not read in full): the weight-enumerator identity behind R4.
- [Naor and Naor 1993](https://doi.org/10.1137/0222053) (not read in full): small-bias sample spaces, the seed sets to which the bias bound of R4 applies.
- [Lang and Weil 1954](https://doi.org/10.2307/2372655) (not read in full): the point-count estimate of R14. Its statement was taken from the introduction of [Ghorpade and Lachaud 2002](https://arxiv.org/pdf/0808.2169) (not read in full).
- [Guttman 1944](https://doi.org/10.1007/bf02288709) (not read in full) and [Chu, Funderlic and Golub 1995](https://doi.org/10.1137/1037124) (not read in full): rank additivity of the Schur complement in R21, proved again in the [Proofs tab](proofs.md).
- [Dickson 1906](https://doi.org/10.1090/s0002-9947-1906-1500764-6) (not read in full): commutative semifields. The instance used in test E10 was verified directly by enumeration.
- OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*, preprint dated 24 November 2026, the 86-page file attached on 8 December: source of the vocabulary of R24–R26 and of the averaging device of R27. Read in full; its proofs were not checked. It is unreviewed, and a [community page](https://mathcommunity.github.io/oai-math-revised/papers/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/) for it, updated 5 December 2026, records no independent verification. None of its theorems is used.
- [Strassen 1988](https://doi.org/10.1515/crll.1988.384.102) (not read in full): the asymptotic spectrum of tensors, the classical theory behind the preprint's Section 2.
- [Ivanyos, Qiao and Subrahmanyam 2016](https://doi.org/10.1007/s00037-016-0143-x) (not read in full): the noncommutative rank of a space of matrices, the quantity h of R24. The bound g ≤ h is proved again in the [Proofs tab](proofs.md).
- [Daykin 1960](https://doi.org/10.1515/crll.1960.203.47) (not read in full) and [García-Armas, Ghorpade and Ram 2011](https://doi.org/10.1016/j.jcta.2010.11.005) (not read in full): a square Hankel matrix over F\_q is nonsingular with probability 1 − 1/q, the value of R33 for Krylov subspaces. The statement was taken from the introduction of the second paper and is checked by enumeration in test E35.
- [Brouwer 2010](https://doi.org/10.1090/conm/531/10453) (not read in full): the squares of the eigenvalues of oppositeness graphs of spherical buildings are powers of q, the classical form of the uniqueness in R34. The statement is taken from [the author's page](https://aeb.win.tue.nl/math/geom/zw198.html). [Glasby, Ihringer and Mattheus 2023](https://doi.org/10.1007/s10623-023-01235-3) (not read in full; Proposition 1.2 was read in the [arXiv version](https://arxiv.org/abs/2207.04678)) give the eigenvalues for complementary subspaces, checked here in E36. The proof of R34 in the [Proofs tab](proofs.md) uses neither.
- [Wolsey 1982](https://doi.org/10.1007/BF02579435) (not read in full): the greedy bound of R36 for the least-cost cover of an integer-valued submodular function. The statement was taken from Young, [Greedy set-cover algorithms](https://www.cs.ucr.edu/~neal/Young08SetCover.pdf), and is checked on 239 lists in test E38.
- [Lovász 1980](<https://doi.org/10.1016/0095-8956(80)90066-0>) (not read in full): matroid matching. For linearly represented matroids a min-max formula and a polynomial algorithm are credited to Lovász in the abstract of [Iwata and Kobayashi](https://arxiv.org/abs/1905.13371) (not read in full). The identity d\* = k − ν of R36 is proved in the [Proofs tab](proofs.md).
- [Karp 1972](https://doi.org/10.1007/978-1-4684-2001-2_9) (not read in full): NP-completeness of exact cover and of three-dimensional matching, the source of the hardness statement in R36.
- [Lindström 1969](https://doi.org/10.1090/S0002-9939-1969-0238738-4) (not read in full) and [Wilf 1968](https://doi.org/10.1090/S0002-9904-1968-12104-4) (not read in full): a matrix whose entry at (x, y) sums a function f over the common lower bounds of x and y factors through the zeta matrix, and its determinant is the product of the values of f. With f = μ(0, ·) on the subspaces this is the system of R37 for k = n. The statement is taken from Lemma 7.1 of Godsil, [An introduction to the Moebius function](https://arxiv.org/abs/1803.06664) (Section 7 was read), where it is given for upper bounds. The proof of R37 in the [Proofs tab](proofs.md) uses only R2 and R34.
- [Chen and Huang 2022](https://doi.org/10.1016/j.disc.2021.112671) (not read in full): the spectrum of the unitary Cayley graph of the ring of n × n matrices over a finite field, the case m = n of the transform in R38. That this graph has exactly n + 1 distinct eigenvalues is taken from Remark 3.10 of [Nguyen and Tân 2026](https://arxiv.org/abs/2603.21239) (not read in full). [Huang and Zhang 2022](https://doi.org/10.1016/j.ffa.2022.102024) (not read in full) treat the graphs on m × n matrices defined by a rank r, with a recursion for their eigenvalues, according to the [review on the MaRDI portal](https://portal.mardi4nfdi.de/wiki/Item:Q2123311). The proof of R38 in the [Proofs tab](proofs.md) uses none of them.
- Serre 1991, [Lettre à M. Tsfasman](https://www.numdam.org/item/AST_1991__198-199-200__351_0/), Astérisque 198–200, 351–353: the bound of R41. A nonzero form of degree d ≤ q in n + 1 variables over F\_q has at most d·q^(n−1) + p\_(n−2) zeros in the projective space, with p\_k = q^k + … + 1. Equality holds only for d hyperplanes through a common subspace of codimension 2, and a form of degree q + 1 vanishes at every point exactly when it is a combination of the forms x\_j·x\_i^q − x\_i·x\_j^q. The letter was read in the Numdam scan, through an automatic account of its text: the statement, the cases of equality and the proof by induction on n. Theorem 2.2 of [Datta and Ghorpade 2015](https://doi.org/10.17323/1609-4514-2015-15-4-715-725) (not read in full) states the same bound. It is checked on 1,394,433 subspaces in test E42.
- [Cafure and Matera 2006](https://doi.org/10.1016/j.ffa.2005.03.003): the explicit form of the Lang–Weil estimate. For an absolutely irreducible hypersurface of degree δ in the affine space of dimension n over F\_q, the number of its points differs from q^(n−1) by at most (δ − 1)(δ − 2)·q^(n−3/2) + 5δ^(13/3)·q^(n−2), with no condition on q (Theorem 5.2). R40 uses it for the irreducible component, and it gives the estimate of R14 with explicit constants. R93 proves the component rule to the order q^(−2) without it. The theorem and the method of its proof, which is elementary and rests on an effective Bertini theorem, were read in the [arXiv version](https://arxiv.org/abs/math/0405302), through an automatic account of its text. The rest of the paper was not read.
- Rosenbrock 1970, State-space and Multivariable Theory (not read): the theorem on controllability indices and invariant factors, of which R42 is the module form. [Zaballa 1987](https://doi.org/10.1016/0024-3795%2887%2990162-5) (not read in full) treats matrices with prescribed rows and invariant factors over an arbitrary field. The proof of R42 in the [Proofs tab](proofs.md) uses neither.
- [Lovász 1989](https://doi.org/10.1007/BF02585470) (not read in full): for a space of matrices spanned by matrices of rank one the largest rank equals the Hall bound, the case of diagonalizable Z in R42. The statement is taken from the introduction of Ivanyos, Qiao and Subrahmanyam 2016, listed above. The [Proofs tab](proofs.md) derives it from the matroid intersection theorem.
- [Lech 1953](https://doi.org/10.1007/BF02590997) (not read in full): the theorem of Skolem, Mahler and Lech for fields of characteristic zero. The zeros of a linear recurrence form finitely many full arithmetic progressions and a finite set. R48 uses it for the finite remainder. The paper did not open from this workspace. The theorem and its proof were read in the lecture notes of Evertse, [P-adic numbers and linear recurrence sequences](https://pub.math.leidenuniv.nl/~evertsejh/padic2011.pdf) (Theorem 7.3), through an automatic account of their text. The sequence is embedded in the p-adic numbers for a suitable prime p and split into the classes modulo p − 1, and each class is a p-adic power series to which Strassmann's theorem applies. The notes prove the embedding for algebraic numbers, which covers integer and rational data, and cite Lech for the other fields of characteristic zero.
- [Berstel and Mignotte 1976](https://doi.org/10.24033/bsmf.1823) (not read in full): the progressions of zeros of a linear recurrence can be computed. The statement was taken from the background section of Kenison, [On the Skolem problem for reversible sequences](https://arxiv.org/abs/2203.07061) (not read in full), and from Section 1.1 of Karimov, Kelmendi, Ouaknine and Worrell, [What's decidable about discrete linear dynamical systems?](https://arxiv.org/abs/2206.11412) (not read in full). The second also states that finding the remaining finite set is equivalent to the Skolem problem. R48 proves the computability again for window sequences, with the period L and an identity test on N terms.
- [Mignotte, Shorey and Tijdeman 1984](https://doi.org/10.1515/crll.1984.349.63) (not read), [Vereshchagin 1985](https://doi.org/10.1007/BF01156238) (not read) and [Bacik 2025](https://doi.org/10.46298/theoretics.25.28) (not read in full; the abstract and the introduction were read in the [arXiv version](https://arxiv.org/abs/2409.01221)): the Skolem problem is decidable for algebraic recurrences of order at most 4, and its decidability in general is open. This is why R50 gives certificates for single instances and no general procedure. That the zeros of a nondegenerate recurrence with a dominant root, for some absolute value, can be found is Proposition 1.3 of Bilu, [Skolem problem for linear recurrence sequences with 4 dominant roots](https://arxiv.org/abs/2501.16290) (not read in full). The dominance certificate of R50 is this method for the window sequence, with the dominant product named by the matroid of W.
- [Kovács and Praeger 1989](https://doi.org/10.2140/pjm.1989.136.283) (not read in full; the abstract was read): an abelian quotient of a permutation group on n points has order at most p^(n/p) for a prime p that divides it, hence at most 3^(n/3). Used for the bound of R85 for every n. For n ≤ 6 the bound of R85 rests on the enumeration of test E53 instead.
- [Bell and Gerhold 2007](https://doi.org/10.1007/s11856-006-0015-1) (not read in full; the abstract of the [arXiv version](https://arxiv.org/abs/math/0506398) was read): the positivity set of a real linear recurrence has a density, which is positive when no dominating characteristic root is positive. Quoted in R87; the weaker statement used there is proved in the [Proofs tab](proofs.md).
- [Ouaknine and Worrell 2013](https://doi.org/10.1137/1.9781611973402.27), [2014a](https://doi.org/10.1007/978-3-662-43951-7_27) and [2014b](https://doi.org/10.1007/978-3-662-43951-7_28) (none read in full; the abstracts of the last two were read): positivity and ultimate positivity for integer recurrences of order at most 5, positivity for simple recurrences of order at most 9, and ultimate positivity for simple recurrences of every order. Quoted in R87 for the cases that need no hypothesis.
- [Lipton and others 2022](https://doi.org/10.1145/3531130.3533328) (not read in full; the abstract was read): the Skolem problem for integer recurrences of order at most 7 that stay integral at negative indices, and for order 5 under the Skolem conjecture. Quoted in R88.
- [Laurent 1984](https://doi.org/10.1007/BF01388597) (not read in full): the solutions of an exponential equation in several integer exponents. Quoted in R89 and R91 for the structure of the failing exponents; the tests of both results do not depend on it.
- [Luca, Ouaknine and Worrell 2022](https://doi.org/10.1007/978-3-031-15839-1_1) (not read in full): polynomial conditions along a linear orbit. R86 is its case for window sequences, proved here from the theorem of Skolem, Mahler and Lech.
- [Jian and He 2026](https://arxiv.org/abs/2612.20482) (not read in full; the abstract was read): a draft on the Skolem problem that starts from tensor geometry. Not used.
- [Cassaigne, Halava, Harju and Nicolas 2014](https://arxiv.org/abs/1404.0644) (not read in full; the abstract was read): undecidability of the mortality problem and of the problems of a zero in a corner for products of integer matrices, among them five matrices of size 3 and two of size 9 for the upper left corner, and six matrices of size 3 for the upper right corner. Quoted in R94.
- [Tzeng 1992](https://doi.org/10.1137/0221017) (not read in full; the abstract was read): the equivalence of two probabilistic automata with n\_1 and n\_2 states is decided in time O((n\_1 + n\_2)⁴). Named in R94 as prior work on its criterion; not used in the proof.
- [Schützenberger 1961](https://doi.org/10.1016/S0019-9958%2861%2980020-X) (not read): linear representations of functions on words. Named in R94 as the origin of its setting; not used.
- The statement files `SkolemProblem.lean`, `SkolemPositivity.lean` and `ZilberPinkConjecture.lean` of list C (items C32, C31 and C40), in the copy that the verification page of 14 December 2026 checked. The first two were read in full and the third in part. R84, the finite part of R86 and the decision in R87 are conditional on them.
- [Strassmann 1928](https://doi.org/10.1515/crll.1928.159.13) (not read): a p-adic power series whose coefficients tend to zero and are not all zero has at most N zeros in the p-adic integers, where N is the largest index at which the absolute value of the coefficients is largest. R50 uses it for the p-adic count. The statement and a proof by induction on N were read in [notes that follow Cassels's Local Fields](https://people.maths.bris.ac.uk/~malab/PDFs/Strassmann.pdf), through an automatic account of their text. The proof is given in the [Proofs tab](proofs.md), so R50 does not depend on the paper.
- Picon 1974, [Sur les termes nuls d'une suite récurrente cubique](https://www.rairo-ita.org/articles/ita/pdf/1974/02/ita197408R300471.pdf), RAIRO Informatique théorique 8 (R-3), 47–61 (not read in full; no DOI): quotes Berstel's sequence with the characteristic polynomial z³ − 2z² + 4z − 4 and its zeros 0, 1, 4, 6, 13 and 52. Beukers 1991, [The zero-multiplicity of ternary recurrences](https://www.numdam.org/item/CM_1991__77_2_165_0/), Compositio Mathematica 77, 165–177 (not read in full; no DOI): a nondegenerate rational recurrence of order 3 has at most six zeros (Theorem 1). See also [Bavencoffe and Bézivin 1995](https://doi.org/10.1007/BF01294857) (not read in full; the abstract was read). Test E43 proves that the list of zeros is complete by the p-adic count with p = 3, without Beukers' theorem.
- [Ryser 1957](https://doi.org/10.4153/CJM-1957-044-3) (not read in full) and [Gale 1957](https://doi.org/10.2140/pjm.1957.7.1073) (not read): a matrix of zeros and ones with row sums R and column sums S exists exactly when S is majorized by the conjugate of R. R47 uses it to describe the weights. The statement was taken from the introduction of [Matrices in A(R, S) with minimum t-term ranks](https://arxiv.org/pdf/1904.11069) (not read in full).
- [Gale 1968](https://doi.org/10.1016/S0021-9800%2868%2980039-0) (not read in full): the greedy basis of a matroid on an ordered set dominates every other basis element by element. R50 and R54 use it to name the extreme products. A proof by exchange is given in the [Proofs tab](proofs.md), so neither result depends on the paper. The statement was taken from the first pages of [The greedy algorithm and Coxeter matroids](https://emis.univie.ac.at/journals/JACO/Volume11_2/k05th1u785jx2860.fulltext.pdf), Journal of Algebraic Combinatorics 11 (not read in full).
- [Hodge 1943](https://doi.org/10.1017/S0305004100017631) (not read): the standard monomials, indexed by the semistandard tableaux of rectangular shape, are a basis of the homogeneous coordinate ring of the Grassmannian in the Plücker embedding. Their number in degree t is the box number of R47. The statement was taken from Section 2.4 of [Standard monomial theory and toric degenerations of Richardson varieties in the Grassmannian](https://arxiv.org/pdf/2103.16208) (not read in full). The bound of R47 by the number of weights does not depend on it.
- [Forbes and Shpilka 2012](https://doi.org/10.1145/2213977.2213995): Theorem 4.1, the rank condenser with the entries (g^i·α)^j for g of order at least n, with at most nr − C(r + 1, 2) failing values of α, and its proof by the Cauchy–Binet expansion and the uniqueness of the heaviest set of columns (their Lemma 4.2). Both were read in the [arXiv version](https://arxiv.org/pdf/1111.0663), through an automatic account of its text; the rest of the paper was not read. R54 contains the theorem. The count k(n − k) for nonzero α is stated in Lemma 2.4 and Corollary 2.5 of Guo (2024), who credits Forbes and Shpilka, Forbes, Saptharishi and Shpilka (2014) and Forbes's thesis; B24 of the known values credits it to Guo.
- [Gabizon and Raz 2008](https://doi.org/10.1007/s00493-008-2259-3) (not read in full): the matrices with the entries α^(ij), B25 of the known values. R54 does not reach them.
- Source papers of general theorems, cited in the [General theorems tab](general-theorems.md) for the number of works that cite them and not otherwise used: [Schwartz 1980](https://doi.org/10.1145/322217.322225) (not read in full), [Zippel 1979](https://doi.org/10.1007/3-540-09519-5_73) (not read in full), [Alon 1999](https://doi.org/10.1017/S0963548398003411) (not read in full), [Rota 1964](https://doi.org/10.1007/BF00531932) (not read in full), [Hall 1935](https://doi.org/10.1112/jlms/s1-10.37.26) (not read in full), [Massey 1969](https://doi.org/10.1109/TIT.1969.1054260) (not read in full), [Edmonds 1971](https://doi.org/10.1007/bf01584082) (not read in full), [Wiedemann 1986](https://doi.org/10.1109/TIT.1986.1057137) (not read in full), [Kaltofen and Saunders 1991](https://doi.org/10.1007/3-540-54522-0_93) (not read in full), [Chen and others 2002](https://doi.org/10.1016/S0024-3795%2801%2900472-4) (not read in full), [Evertse, Schlickewei and Schmidt 2002](https://doi.org/10.2307/3062133) (not read in full) and [Blokhuis and Lavrauw 2000](https://doi.org/10.1023/A:1005283806897) (not read in full). Each was matched to its Crossref record on 10 December 2026.
- Counts of use: the arXiv search interface for the records that name a theorem, and Crossref for the works that cite a source paper, both read on 10 December 2026. The phrases searched and the limits of both counts are in the [General theorems tab](general-theorems.md).
- Mathlib v4.36.0, commit of 16 November 2026: searched for the general theorems. Every declaration named in this report was checked in its source.
- [Drungilas and Dubickas 2004](https://doi.org/10.1017/s0013091503000427) (not read in full), [Dubickas 2012](https://doi.org/10.1017/S1446788712000183) (not read in full; the abstract and an automatic summary of its statements were read) and [Dubickas 2017](https://doi.org/10.3336/gm.52.2.03) (not read in full; the abstract was read): roots of unity as quotients of two roots of a polynomial. The first reports the bound φ(r) ≤ deg for conjugate roots, and the second bounds the least power that removes every such quotient of one polynomial. R96 treats roots that need not be conjugate and the least common multiple over all polynomials of a degree.
- [Kovács and Praeger 2000](https://doi.org/10.1017/s0004972700018797) (not read in full; the abstract was read), [Franchi 2011](https://doi.org/10.1017/S000497271100267X) (not read in full; the abstract was read) and [Johnson 1971](https://doi.org/10.2307/2373739) (not read): the least degree of a faithful permutation representation, and the conjecture that an abelian quotient does not need a larger degree. Named in R96 for the set of R85; not used.
- [Homma and Kim 2013](https://doi.org/10.1016/j.laa.2012.08.032) (not read in full; the abstract was read), [Tironi 2017](https://doi.org/10.1016/j.ffa.2017.06.015) (not read in full; the statement of its main theorem was read in a search excerpt of the arXiv version), [Cheng 2025](https://doi.org/10.4310/PAMQ.250402030943) (not read in full; the abstract was read) and [Shioda 1974](https://doi.org/10.1007/BF01350715) (not read): hypersurfaces of degree q + 1 through every point of a projective space over F\_q, given by an alternating matrix, and the hypersurfaces x^(q)·A·x = 0 in general. Step 1 of R97 is proved again in the [Proofs tab](proofs.md); the other steps do not use these works.
- [Miyazaki and Pink 2024](https://doi.org/10.1353/ajm.2024.a923236), [Bennett 2001](https://doi.org/10.4153/cjm-2001-036-6), [Evertse, Schlickewei and Schmidt 2002](https://doi.org/10.2307/3062133) and [Bertók and Hajdu 2016](https://doi.org/10.1090/mcom/3002) (none read in full; the abstracts were read), and [Mihăilescu 2004](https://doi.org/10.1515/crll.2004.048), [Wiles 1995](https://doi.org/10.2307/2118559) and [Győry and Yu 2006](https://doi.org/10.4064/aa123-1-2) (none read): exponential Diophantine equations and equations in multiplicative groups, quoted in R98. No proof of this report depends on them.
- [Schmidt 1999](https://doi.org/10.1007/BF02392575) (not read), [Amoroso and Viada 2011](https://doi.org/10.4064/aa147-4-4) (not read in full; the abstract was read) and [Jameson 2006](https://doi.org/10.1017/s0025557200179628) (not read in full): the number of zeros of a recurrence, and Laguerre's rule of signs. The rule is proved again in the [Proofs tab](proofs.md) for R99.
- [de Seguins Pazzis 2010](https://doi.org/10.1016/j.laa.2010.04.017) (not read in full; the abstract and the main theorem were read), [Bergman and Lenstra 1989](https://doi.org/10.1016/0021-8693%2889%2990275-5) (not read in full; the abstract was read) and [Ben Yaacov and Wagner 2020](https://doi.org/10.1017/jsl.2020.29) (not read in full; an automatic summary of the arXiv version was read): the two theorems on which R101 rests, and a version of the second for families of subspaces.
- [Carlyle and Paz 1971](https://doi.org/10.1016/S0022-0000%2871%2980005-3) (not read) and [Kiefer and others 2013](https://doi.org/10.2168/LMCS-9%281:8%292013) (not read): realizations of functions on words by matrices and the complexity of their equivalence. Prior work on the setting of R94, found in the second review; not used.
- OpenAI, four manuscripts on Beal's conjecture dated 14 December 2026 with a Lean development, in the repository openai/math (commit d8a83e9): the first manuscript and the guide to the Lean files were read in part; the Lean files were searched as text and not built. Quoted in R98 and R100; nothing is derived from them.
