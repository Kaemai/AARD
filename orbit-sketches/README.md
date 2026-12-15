[← All findings](../README.md)

*For independent review · version 9 · 8 December 2026*

> **Note of 15 December 2026.** This page calls Hypothesis S an assumption and the Skolem problem open. That
> was the state on 8 December. The hypothesis is part of a Lean statement published by Levent Alpöge on
> 7 December 2026, and Lean proofs of his statements were posted and independently checked from 12 to
> 14 December. They were not checked here. The note at the end of
> [the known values](../preservation-mechanisms/aard/known-values.md) gives the record. The page below is
> unchanged.

# Random Krylov matrices of a nonderogatory matrix: independent minors and rank preservation

Elimination without pivoting works only if the leading minors of the matrix are nonzero, and multiplying by random structured matrices makes them so. Two families used for this, the triangular Toeplitz matrices (Kaltofen and Saunders, 1991) and the *f*-circulant matrices (Pan and Zhao, 2017), are Krylov matrices: their rows are *s*, *sZ*, …, *sZ*<sup>n−1</sup> for a random row *s* and a fixed matrix *Z*. This page shows three things. Every nonderogatory *Z* can take their place, and no other can. Over a field with *q* elements, counting replaces the Schwartz–Zippel lemma: one leading minor fails with probability below 2/(*q* − 1) whatever its order, and the first *r* with probability below 2*r*/(*q* − 1). That holds for moduli without small factors and, new in version 5, for the unit triangular Toeplitz matrices of 1991 themselves, where the published bound is *r*(*r* + 1)/*q*. And a matrix of rank *r* is recovered exactly from two sketches, with a check. Version 6 adds two applications. With an irreducible modulus the full Krylov matrix is one multiplication in the field with *q*<sup>n</sup> elements, and as a preconditioner it lets Wiedemann's method solve singular systems and sample null spaces over F<sub>q</sub> itself for *q* ≥ 3, and over F<sub>4</sub> for matrices over F<sub>2</sub>, with answers that are always correct and samples that are exactly uniform. And the probability that a Jacobi–Trudi determinant vanishes is bounded through the Durfee square of the shape. Neither is a problem that only these methods solve: for the first, the method of Mulders (2000) solves it over every field, and where a sparse matrix can be stored, direct solvers such as SpaSM are the usual tool; for the second the result is partial. Version 9 places the first application in that context: the reduction it rests on is due to Mulders and Villard, ours is another multiplier for it, and his multiplier is measured beside ours. Version 9 also adds formal proofs: 116 theorems are now checked in Lean. Version 7 adds a section on a fixed seed read through a sliding window. Its propositions are unconditional. One corollary assumes an effective solution of the Skolem problem; that is stated as a hypothesis, and it is not proved here. Version 8 puts the first application in a form that can be tested without figures from other papers: exact predictions, and one program that measures seven kinds of multiplier under one solver. In those measurements a circulant multiplier did as well as ours on matrices that were not built against it; what the irreducible modulus adds is the guarantee. The first result extends two published theorems. The others were not located in the literature, which is not a claim that they are new. In the files a Krylov matrix with a random first row is called an orbit sketch.

Kareem Ibrahem · AARD project

## The statement

Let *Z* be an *n* × *n* matrix over a field F. For a row vector *s*, the seed, the Krylov matrix *O*<sub>m</sub>(*Z*, *s*) is the *m* × *n* matrix with rows *s*, *sZ*, …, *sZ*<sup>m−1</sup>. *Z* is **nonderogatory** when some row vector *e* makes *e*, *eZ*, …, *eZ*<sup>n−1</sup> a basis. Over a finite field F<sub>q</sub>, seeds are uniform. Numbers are those of the proof; each result is marked known, elementary, an extension, or not located.

1.  **T4****Independent minors.** If *Z* is nonderogatory then, for every *k* ≤ *n*, the maximal minors of *O*<sub>k</sub>(*Z*, *s*) are **linearly independent polynomials in the seed entries**. *\[Extension\]* Known for the modulus *t*<sup>n</sup> (1991) and, in a one-sided form over the complex numbers, for *t*<sup>n</sup> − *f* (2017).
2.  **T5****Criterion.** For a nonderogatory *Z* and a subspace *W* of dimension *k*, with seed entries from a finite set *S*, *O*<sub>k</sub>(*Z*, *s*) is injective on *W* with probability at least **1 − *k*/\|*S*\|**. If the minimal polynomial of *Z* has degree *d* \< *n*, no seed is injective on any subspace of dimension *d* + 1. *\[Extension; the converse is elementary\]*
3.  **T6****Two-sided.** For nonderogatory *Z* and *Z′* and a matrix *A* of rank at least *r*, the leading minors of orders 1, …, *r* of *O*<sub>n</sub>(*Z*, *s*) · *A* · *O*<sub>n</sub>(*Z′*, *s′*)<sup>T</sup> are all nonzero with probability at least **1 − *r*(*r* + 1)/\|*S*\|**. *\[Extension of Kaltofen and Saunders, Theorem 2\]*
4.  **T8****Counting bound.** Over F<sub>q</sub>, if no irreducible factor of the characteristic polynomials of *Z* and *Z′* has degree below *r*, each of those minors, in particular the minor of order *r* alone, vanishes with probability less than **2/(*q* − 1)**, whatever *r* and *n*, and all of them are nonzero with probability at least **1 − 2*r*/(*q* − 1)**. On one side the bound is 1/(*q* − 1) (Theorem 7). Here *Z* and *Z′* need not be nonderogatory. *\[Not located; the proof is a union bound, on each side the counting argument of the Wozencraft ensemble\]*
5.  **T19****Nonsingular seeds.** Call a seed nonsingular when the full Krylov matrix *O*<sub>n</sub>(*Z*, *s*) is nonsingular. For a nonderogatory *Z* over F<sub>q</sub> and a subspace of dimension *k*, fewer than ***q*<sup>n</sup>/(*q* − 1)** nonsingular seeds fail, whatever *k*. So a uniform seed fails with probability below *ν* + 1/(*q* − 1), where *ν* is the probability that a seed is singular. For the triangular Toeplitz matrices, modulus *t*<sup>n</sup>: below **2/*q***, and below **1/(*q* − 1)** when the first entry is 1, where the Schwartz–Zippel lemma gives *k*/*q*. *\[Not located\]*
6.  **T20****Two sides, no condition on the factors.** For nonderogatory *Z* and *Z′* over F<sub>q</sub>, a leading minor of any order vanishes with probability below 2/(*q* − 1) + *ν* + *ν′*. For unit triangular Toeplitz matrices on both sides, the preconditioner of Kaltofen and Saunders: each minor below **2/(*q* − 1)**, and the first *r* all nonzero with probability above **1 − 2*r*/(*q* − 1)**, where the bound of 1991 is *r*(*r* + 1)/*q*. With uniform first rows: (4*r* − 2)/*q*. *\[Not located\]*
7.  **P21****How sharp.** Explicit inputs for the modulus *t*<sup>n</sup>. A subspace on which a uniform seed fails with probability exactly 2/*q* − 1/*q*<sup>3</sup>, against the bound 2/*q*. A subspace on which a seed with first entry 1 fails with probability exactly 1/*q* + 1/*q*<sup>2</sup>, the bound for *k* = 2. The exchange matrix, for which the first *r* minors are all nonzero with probability exactly (1 − 1/*q*)<sup>r</sup>: so 2*r*/(*q* − 1) is within a factor of about 2, and no bound can be below about *r*/*q*. *\[Elementary computations\]*
8.  **C22****Jacobi–Trudi determinants.** With *h*<sub>0</sub> = 1 and *h*<sub>1</sub>, *h*<sub>2</sub>, … uniform on F<sub>q</sub>, the determinant of the matrix (*h*<sub>λ<sub>i</sub> − i + j</sub>) of a partition with *k* parts vanishes with probability at most *q*<sup>−1</sup> + … + *q*<sup>−k</sup>. This is the union bound of the value conjectured by Anzis and others. Sharpened by P27. *\[Corollary of T19\]*
9.  **T23****General position.** Let *g* be irreducible of degree *n* over F<sub>q</sub>, and let *M*<sub>h</sub> be multiplication by *h* in the field F<sub>q</sub>\[*t*\]/(*g*): the transpose of a full Krylov matrix. For subspaces *C* and *N* of dimensions *a* and *b*, the sum over all *h* ≠ 0 of *q*<sup>dim(*M*<sub>h</sub>*C* ∩ *N*)</sup> − 1 equals (*q*<sup>a</sup> − 1)(*q*<sup>b</sup> − 1) exactly. So at most **(*q*<sup>a</sup> − 1)(*q*<sup>b</sup> − 1)/(*q* − 1)** multipliers make *M*<sub>h</sub>*C* meet *N*, a proportion below *q*<sup>a+b−n</sup>/(*q* − 1). It fails for the modulus *t*<sup>n</sup>. *\[Elementary; the count of the Wozencraft ensemble, for two arbitrary subspaces\]*
10. **C24****No nilpotent blocks.** For a matrix *A* of rank *r* with 0 \< *r* \< *n*, the matrix *AM*<sub>h</sub> has no nilpotent Jordan block of size above 1, for all but a proportion below **1/(*q* − 1)** of the multipliers. The same holds for *M*<sub>h</sub>*A*. This is the property that Wiedemann's method needs for a singular matrix. *\[Corollary of T23; as a preconditioner, not located\]*
11. **P25****No multiplication by invertible matrices does much better.** For random invertible *P* and *Q* with any distribution, some matrix *A* of rank *r* leaves a nilpotent block in *QAP* with probability at least *κ* = 1 − (1 − *q*<sup>−1</sup>)···(1 − *q*<sup>−r</sup>) / ((1 − *q*<sup>r−n−1</sup>)···(1 − *q*<sup>−n</sup>)). The bound of C24 is at most 1/((*q* − 1)(1 − *φ*(*q*))) times *κ*, where *φ*(*q*) is the product of all 1 − *q*<sup>−j</sup>: a factor below 1.14 for *q* = 3 and 1.08 for *q* = 4. Over F<sub>2</sub>, *κ* is above 0.71 for *n* ≥ 18. *\[Elementary\]*
12. **T26****Singular systems and null spaces over a small field.** Let *q* ≥ 3. Wiedemann's algorithm with deflation, run on *AM*<sub>h</sub> for a random *h*, returns a solution of *Ax* = *b* whenever it returns; a multiplier is discarded with probability below 1/(*q* − 1), and the expected number of products by *A* is below **16*n*** for *q* = 3, 11*n* for *q* = 4 and 9.2*n* for *q* ≥ 5, each with one multiplication in the field with *q*<sup>n</sup> elements. For a uniform *v*, the vector *v* − solve(*Av*) is **exactly uniform** on the null space, for every *A*. From *m* such samples the rank is never underestimated and is right with probability above 1 − *q*<sup>d−m</sup>/(*q* − 1), *d* the nullity. A matrix over F<sub>2</sub> is handled over F<sub>4</sub>. *\[Not located in this form; the solver is Wiedemann's, the sampling argument that of Kaltofen and Saunders. The reduction to a product without nilpotent blocks is that of Mulders (2000), who credits Villard; the multiplier, the exact count and the uniform sampler were not located\]*
13. **P27****Jacobi–Trudi determinants and the Durfee square.** Let *D* be the side of the Durfee square of a partition, the number of *i* with λ<sub>i</sub> ≥ *i*. The corank of the Jacobi–Trudi matrix never exceeds *D*. The mean of (*q*<sup>corank</sup> − 1)/(*q* − 1) is exactly *q*<sup>−1</sup> + … + *q*<sup>−D</sup>. So the determinant vanishes with probability at most ***q*<sup>−1</sup> + … + *q*<sup>−D</sup>**, with equality for hooks. This is within a factor 1/((*q* − 1)(1 − *φ*(*q*))) of the bound conjectured by Anzis and others, and it is not a proof of that conjecture. *\[Not located\]*
14. **P28****Distinct hook lengths.** If the *D*<sup>2</sup> hook lengths of the cells of the Durfee square are pairwise distinct, the probability is exactly 1 − (1 − *q*<sup>−1</sup>)···(1 − *q*<sup>−D</sup>), that of a uniform *D* × *D* matrix. The same expression is not an upper bound for every shape: for (6, 3, 3, 2, 1), with *D* = 3, the probability is 11/16 over F<sub>2</sub> and 35/81 over F<sub>3</sub>, more by exactly (*q* − 1)/*q*<sup>6</sup>. *\[Elementary, from Giambelli's formula; contains Proposition 5.9 of Anzis and others\]*
15. **P29****Windows of one Krylov sequence.** Keep the seed and move the window: the rows *sZ*<sup>m</sup>, …, *sZ*<sup>m+k−1</sup>. For a subspace *W* of dimension *k* the determinants of the windows on *W* form a linear recurrence sequence of order *N*, the binomial coefficient of *n* and *k*; its characteristic polynomial is that of the *k*-th compound matrix of *Z*. If the *N* products of *k* eigenvalues are distinct and nonzero and the seed is cyclic, **no subspace fails *N* consecutive windows**, and some subspace fails *n* − 1. *\[Elementary; not searched for separately\]*
16. **P30****Finite fields.** If the characteristic polynomial is primitive over F<sub>q</sub>, the windows at *q*<sup>n</sup> − 1 consecutive shifts are the sketches of all nonzero seeds, each once. So at most **(*q*<sup>k</sup> − 1)(*q*<sup>n−k</sup> − 1)/(*q* − 1)** of them fail on a given subspace. For a matrix, a seed and a subspace with integer entries the same count holds for any *p*<sup>n</sup> − 1 consecutive shifts, when the characteristic polynomial is primitive modulo the prime *p*. *\[Elementary, from T23\]*
17. **P31****Characteristic zero.** The failing shifts form a finite set together with finitely many arithmetic progressions. If *Z* is invertible, no quotient of two different products of *k* eigenvalues is a root of unity and the seed is cyclic, then only finitely many windows fail on any subspace, at most exp((6*N*)<sup>3N</sup>). With real positive eigenvalues at most *N* − 1 fail, and that number is attained for *k* = 1 and *k* = *n* − 1. *\[Known theorems applied: Skolem, Mahler and Lech; Evertse, Schlickewei and Schmidt (2002)\]*
18. **C32****Where the windows fail: a conditional statement.** *Assume Hypothesis S*, an effective solution of the Skolem problem: a computable bound, in terms of the order of an integer recurrence and of the size of its coefficients and first terms, below which a zero occurs if there is one and beyond which the zeros are periodic. Then for integer data the failing shifts can be computed, and when P31 gives finitely many failures every window beyond the bound is injective on the subspace. **The paper does not prove Hypothesis S**, and the Skolem problem is open. Without the hypothesis: to decide whether every window is injective is exactly as hard as the Skolem problem, and for *k* = 1 it is that problem. *\[The first two statements are conditional on a hypothesis that is not proved; the last is known as the relation between the Skolem problem and the Orbit Problem\]*
19. **P33****When the solver answers.** Put any matrix *P*, invertible or not, in the place of the multiplier, and let *B* = *AP*. The solver answers **exactly the right-hand sides in the column space of *B*<sup>n</sup>**, with probability 1, and discards the multiplier for every other one. So for a random right-hand side in the column space of *A*, one multiplier leads to an answer with probability *q* to the power rank(*B*<sup>n</sup>) − rank(*A*). The mean of this over the multipliers of a family is its **answer probability** on *A*; it is fixed by ranks, and it lies between 1 − *ε* and 1 − *ε*(1 − 1/*q*), where *ε* is the probability that a multiplier leaves a nilpotent block or loses rank. *\[Elementary; not searched for separately\]*
20. **P34****Exact values of T23.** For subspaces of dimensions *a* ≤ *b*, the number of multipliers *h* with *hC* ∩ *N* ≠ 0 lies between *q*<sup>b</sup> − 1 and (*q*<sup>a</sup> − 1)(*q*<sup>b</sup> − 1)/(*q* − 1). For *a* = 1 the two agree: on every matrix of rank 1 or *n* − 1 **exactly *q*<sup>n−1</sup> − 1 of the *q*<sup>n</sup> − 1 multipliers fail**. For *n* = 2*a* both ends are attained: the upper one by the subfield *L* with *q*<sup>a</sup> elements and the subspace of the *x* + *θx*<sup>q</sup>, *x* in *L*. So the constant 1/(*q* − 1) of C24 cannot be improved, and over F<sub>2</sub> the failing proportion can be as close to 1 as one likes. A uniform invertible matrix fails with probability exactly *κ* on every matrix, so *κ* (P25) is attained. *\[Elementary; the extremal pair is a scattered subspace in the sense of finite geometry (Lavrauw, 2016)\]*
21. **P35****Multipliers that cannot serve.** If the multipliers of a family all carry one subspace to itself, there is a matrix on which **every one of them fails**. This covers multiplication modulo any reducible polynomial, hence the triangular Toeplitz matrices (*t*<sup>n</sup>) and the circulants (*t*<sup>n</sup> − 1), and the diagonal matrices over any extension field. On a strictly triangular matrix, diagonal and triangular multipliers answer nothing at all. A natural case: on the Laplacian of a connected graph a circulant multiplier changes nothing, and every one fails when the characteristic divides the number of vertices. Multiplication modulo an irreducible polynomial has no invariant subspace, and T23 is the quantitative form. *\[Elementary; not searched for separately\]*
22. **P36****A solution, or a certificate that there is none.** If *b* is outside the column space, a uniform vector *w* of the left null space has *w* · *b* = 0 with probability exactly 1/*q*, and a *w* with *w* · *b* ≠ 0 proves that there is no solution. The sampler of T26 supplies such vectors, so trying a multiplier and a left null vector in turn settles every system, and never wrongly. *\[Known in substance: the certificate is Lemma 4.5 of Mulders (2000), and his Corollary 4.2 finds one with probability bounded below. Added here: the exact probability 1/*q*\]*
23. **C14****Which *f*.** For *g* = *t*<sup>n</sup> − *f* the Krylov matrix is the *f*-circulant matrix of Pan and Zhao. When *t*<sup>n</sup> − *f* is irreducible over F<sub>q</sub>, for example for *n* a power of 2, *q* ≡ 1 mod 4 and *f* a non-square, T8 holds for every *r*. The choices *f* = 0 and *f* = 1 are covered by T20 and C18. *\[Corollary\]*
24. **C18****The plain circulant.** For *g* = *t*<sup>n</sup> − 1 with *n* prime and *q* a primitive root modulo *n*, one side fails with probability below 2/(*q* − 1) and one two-sided minor below 4/(*q* − 1), for orders up to *n* − 1. In general the bound is the number of divisors of low degree of the modulus, over *q* − 1. In the cases enumerated the circulant fails about twice as often as an irreducible modulus in the worst case, and no more. *\[Corollary of Theorems 7 and 8\]*
25. **C15****Rank and recovery from two sketches.** Let *L* be the first *k* rows of such a Krylov matrix and *R* the transpose of the first *k* rows of another, with moduli as in T8, and let *A* have rank *r* ≤ *k*. Then the rank of *LAR* never exceeds *r* and equals *r* with probability more than **1 − 2/(*q* − 1)**. When it does, ***A* = (*AR*<sub>J</sub>)(*L*<sub>I</sub>*AR*<sub>J</sub>)<sup>−1</sup>(*L*<sub>I</sub>*A*)** for any *r* rows *I* and columns *J* on which *LAR* is nonsingular, so the sketches *LA* and *AR*, 2*kn* numbers, determine *A*. With *k* = *r* + *j* rows and columns an attempt fails with probability below **2*q*<sup>−j</sup>/(*q* − 1)**, over F<sub>2</sub> as well. A failed attempt returns a matrix of too small a rank; checking that it reproduces both sketches costs no further product with *A*, and a failure passes that check with probability below *q*<sup>2(r−k)</sup>/(*q* − 1)<sup>2</sup>. *\[Elementary, given P1 and T8; the factorization is the generalized Nyström, or skeleton, decomposition\]*
26. **T16****Seeds on a curve.** One random field element *α* can replace the *n* entries of a seed. For the seed (*u*<sub>0</sub>, *u*<sub>1</sub>*α*, …, *u*<sub>n−1</sub>*α*<sup>n−1</sup>) with a fixed *u*, at most ***k*(*n* − 1)** values of *α* fail on a given subspace of dimension *k*, for every nonderogatory *Z*. With one element on each side, the leading minors of orders 1, …, *r* are all nonzero with probability at least 1 − *r*(*r* + 1)(*n* − 1)/\|*S*\|. *\[Extension of Forbes and Shpilka; not located for other matrices\]*
27. **C17****A deterministic family.** Any *k*(*n* − 1) + 1 values of *α* contain one whose seed is injective on a given subspace of dimension *k*, and any grid of ((*n* − 1)*r*(*r* + 1)/2 + 1)<sup>2</sup> pairs (*α*, *β*) contains one for which the first *r* leading minors are nonzero. *\[Restatement of T16\]*
28. **P1****Separation.** Over F<sub>q</sub>, a fixed input *x* is sent to zero by *O*<sub>m</sub>(*Z*, *s*) with probability exactly *q*<sup>−min(m, d)</sup>, where *d* is the dimension of the span of *x*, *Zx*, *Z*<sup>2</sup>*x*, … *\[Known\]*
29. **P2****Readout.** The sequence *sZ*<sup>i</sup>*x* has the minimal polynomial of *x* with probability equal to the product of 1 − *q*<sup>−deg p</sup> over its irreducible factors *p*, and the first 2*d* terms determine it. *\[Known\]*
30. **P10****Exact injectivity.** Over F<sub>q</sub>, the probability that *O*<sub>m</sub>(*Z*, *s*) is injective on a subspace *W* is the sum, over all subspaces *U* of *W*, of (−1)<sup>dim U</sup> · *q*<sup>C(dim U, 2)</sup> · *q*<sup>−D(U)</sup>, where *D*(*U*) is the dimension of *U* + *ZU* + … + *Z*<sup>m−1</sup>*U*. *\[Elementary\]*
31. **C13****Companion matrices.** For a monic *g* of degree *n*, the transpose of its companion matrix is nonderogatory, and its Krylov matrix is multiplication by a random polynomial modulo *g*. If every irreducible factor of *g* has degree at least *m*, then P1 holds with *q*<sup>−m</sup> for *m* rows and T8 holds for *r* ≤ *m*. *\[Corollary\]*

The paper has four contributions, and they are modest: Theorem 4 with its consequences Theorems 5 and 6; Theorem 8; Theorems 19 and 20, which remove the condition on the factors; and Theorem 16. Version 6 adds two applications, T23 to T26 and P27 to P28. Version 7 adds P29 to C32, on a fixed seed read through a sliding window; C32 is conditional on a hypothesis that is not proved. Version 8 adds P33 to P36, which sharpen T23 to T26, and a benchmark. Version 9 changes no statement; it revises the status of T26, P33 and P36 after the report of Mulders was read, and formalizes T23, C24 and parts of T26 and P33 to P36. Everything else is known or elementary and is proved again so that the account is self-contained.

## Materials

*PDF · 1 page*

### Summary

The statement, why it holds, how to verify it, what is machine-checked, and related published work.

[Open](files/Orbit_sketch_summary.pdf)

*PDF · 59 pages*

### Complete proof

Version 9. Thirty-six results with proofs, each marked with its status and its sources: the two known laws, independent minors (two proofs), the criterion and the two-sided theorem, counting bounds, two exact formulas, two variations, companion matrices with an application, binomial moduli, recovery from two sketches, seeds on a curve, the circulant, nonsingular seeds and the triangular Toeplitz matrices, two applications (Section 13 on singular systems and null spaces over a small field, Section 14 on Jacobi–Trudi determinants), Section 15 on a fixed seed read through a sliding window, in which one corollary is conditional on a hypothesis that is not proved, and, new in this version, Section 16, which states the first application as predictions that a test can refute and reports a benchmark. Section 1.4 gives the status of each result and maps the numbers of versions 1 and 2 to the present ones.

[Open](files/Orbit_sketch_proof.pdf)

*LaTeX source*

### Proof source

For reviewers who want to annotate or rebuild the proof.

[View](files/Orbit_sketch_proof.tex)

*Python 3 · 1,028 lines*

### Verification script

`verify_orbit_sketch.py`

Tests every numbered result of the proof against enumeration of every seed, pair of seeds or sequence, over prime fields and over F<sub>4</sub>, F<sub>8</sub> and F<sub>9</sub>, and tests the lowest terms on which the first proof of Theorem 4 rests. No packages; under a minute.

[View](files/verify_orbit_sketch.py)

*Python 3 · 558 lines*

### Applications

`orbit_sketch_applications.py`

Four problems solved with a random Krylov matrix and compared with the theorems: the rank of a matrix without pivoting, a sketch that keeps a subspace, fingerprints, and a minimal polynomial read from one projection. No packages; about ten seconds.

[View](files/orbit_sketch_applications.py)

*Python 3 · 535 lines*

### Recovery, moduli and curve seeds

`orbit_sketch_recovery.py`

Checks the additions of version 4: which *f*-circulant matrices get the counting bound, the rank and the exact recovery of a matrix from two sketches, and seeds with one random element. Small cases are enumerated over every pair of seeds and every subspace. No packages; about twenty seconds.

[View](files/orbit_sketch_recovery.py)

*Python 3 · 1,032 lines*

### Shift, circulant, and recovery with a check

`orbit_sketch_shift_circulant.py`

Checks the additions of version 5 over every subspace and every seed or pair of seeds in small cases: the circulant, the count for nonsingular seeds and its duality, the worst cases for the modulus *t*<sup>n</sup>, the explicit examples, the two-sided bounds, recovery with more rows than the rank and with the check, the shift-register hash, and the deterministic family. No packages; about twenty seconds.

[View](files/orbit_sketch_shift_circulant.py)

*C · 290 lines*

### Worst cases by exhaustive search

`shift_worst_case.c`

Enumerates every subspace and every seed for the modulus *t*<sup>n</sup>, or any other modulus, and every matrix *A* for two sides in small cases. It produced Table 3 of the proof; the output of the full run is supplied. Needs a C compiler; the largest cases take minutes.

[View](files/shift_worst_case.c) · [Output of `table 2` (about a minute)](files/shift_worst_case_table.txt)

*Python 3 · 1,182 lines*

### Application: singular systems over a small field

`orbit_sketch_small_fields.py`

Checks Section 13 of the proof. Every multiplier is tried on pairs of subspaces and on singular matrices over seven fields; the solver is run with every multiplier on small matrices and each answer is checked by multiplication; the sampler is fed every vector and its outputs are counted; then matrices of size 512 over F<sub>5</sub> and 700 over F<sub>2</sub> are solved. No packages; about twenty seconds. With the word `large` it solves sizes 2,048 and 2,000, in a few minutes.

[View](files/orbit_sketch_small_fields.py) · [Output](files/small_fields_default_run.txt) · [Output of the large run](files/small_fields_large_run.txt)

*Python 3 · 324 lines*

### Application: Jacobi–Trudi determinants

`orbit_sketch_jacobi_trudi.py`

Checks Section 14 of the proof on every partition in a range and every value of the variables: the corank, the exact mean and the bound of Proposition 27, Giambelli's formula, the exact value of Proposition 28, the conjectured bound, and the shape for which the sharper form fails. No packages; under ten seconds.

[View](files/orbit_sketch_jacobi_trudi.py) · [Output](files/jacobi_trudi_default_run.txt)

*C · 161 lines*

### Jacobi–Trudi determinants by exhaustive search

`jacobi_trudi_search.c`

Enumerates every tuple for every partition in a range over F<sub>2</sub>, F<sub>3</sub>, F<sub>5</sub> or F<sub>7</sub> and compares the counts with Propositions 27 and 28, with the conjectured bound and with its sharper form. All comparisons are between integers. It produced the counts of Section 14; the outputs of those runs are supplied. Needs a C compiler; the largest recorded run took about three quarters of an hour on one core, a run to `2 13` two seconds.

[View](files/jacobi_trudi_search.c) · [Outputs of the recorded runs](files/jacobi_trudi_search_runs.txt)

*Python 3 · 809 lines*

### A fixed seed and sliding windows

`orbit_sketch_sliding_windows.py`

Checks Section 15 of the proof: the recurrence of the window determinants; runs of failing windows; every subspace and every shift of a period over finite fields with a primitive characteristic polynomial; integer sequences with failures planted at chosen shifts; the complete set of failing shifts for a matrix with positive eigenvalues; and the Skolem problem as the case *k* = 1. It does not test Hypothesis S, and no computation of this kind could. No packages; about five seconds.

[View](files/orbit_sketch_sliding_windows.py) · [Output](files/sliding_windows_default_run.txt)

*Python 3 · 1,420 lines*

### Benchmark: seven multipliers under one solver

`orbit_sketch_benchmark.py`

The evaluation of Section 16. Every pair of subspaces in ten small cases, for the exact values of P34; the solver with every multiplier and every right-hand side, for P33; every unit of seven reducible moduli, for P35; then seven families of multipliers on ten matrices over F<sub>2</sub>, F<sub>3</sub> and F<sub>5</sub>, with the answer probability computed from ranks; solves end to end with every product by the matrix counted; and the sampler, the rank and the certificate of P36. No figure in it comes from another paper. No packages; about a minute, and about eight minutes with the word `full`. With `matrix=FILE` it runs the families on a matrix of your own; the example is the Laplacian of a path with 15 vertices.

[View](files/orbit_sketch_benchmark.py) · [Output](files/benchmark_default_run.txt) · [Output of the long run](files/benchmark_full_run.txt) · [Example matrix](files/orbit_sketch_benchmark_example.txt) · [Output for the example](files/benchmark_example_run.txt)

*Lean 4 · 14 files · 2,991 lines*

### Machine-checked proofs: Lean files

Formal proofs of the main statements of Theorems 4 to 8 and of Propositions 1, 10 and 12, and, new in version 9, of Theorem 23, Corollary 24 and the algebraic parts of Theorem 26 (b) and Propositions 33 to 36: 116 theorems. The other results added in versions 4 to 8 are not formalized. Lean 4.37.0-rc1 with Mathlib and TauCeti. One file per topic:

[Independent minors](files/Minors.lean "Minors.lean") · [Bounds over a sample set](files/Probability.lean "Probability.lean") · [Separation law](files/Krylov.lean "Krylov.lean") · [Exact separation](files/Sketch.lean "Sketch.lean") · [Two-sided bound](files/TwoSided.lean "TwoSided.lean") · [Any matrix](files/General.lean "General.lean") · [Linear bound](files/Linear.lean "Linear.lean") · [Exact injectivity](files/Injectivity.lean "Injectivity.lean") · [Companion matrices](files/Companion.lean "Companion.lean") · [Companion corollary](files/Design.lean "Design.lean") · [Double count](files/Counting.lean "Counting.lean") · [Coprime polynomials](files/Poly.lean "Poly.lean") · [General position (T23, C24, P34)](files/GeneralPosition.lean "GeneralPosition.lean") · [Algebra of the solver (P33, T26, P35, P36)](files/Solver.lean "Solver.lean")

*Zip archive*

### Lean project to rebuild the proofs

`orbit-sketch-lean.zip`

All fourteen Lean files with the build configuration, an axiom check and its output, and a table matching each result of the proof to its Lean name. Rebuilt and checked for version 9, which added two files and 23 theorems.

<a href="files/orbit-sketch-lean.zip" download="">Download</a>

*Markdown · notes*

### Literature notes

`Orbit_sketch_literature.md`

The literature searches since version 3, source by source: what each paper states, how it was read, and how it bears on each result. It records the papers that versions 1 and 2 missed, the reading done for versions 5 to 8, and, in its eighth round, the full reading of the report of Mulders (2000), which versions 6 to 8 did not have, with a plain account of what it means for the claims of Section 13.

[View](files/Orbit_sketch_literature.md)

*Text file · SHA-256*

### Checksums for every file

`SHA256SUMS.txt`

SHA-256 fingerprints of every file above, so a copy received elsewhere can be matched to this one.

[View](files/SHA256SUMS.txt)

## How to verify it independently

1.  **Read the scripts.** Eight files of plain Python 3 with no packages. The first enumerates, for each case, **every** seed (or every pair of seeds, or every sequence), tabulates what happens, and compares the table with the formula or bound. The enumeration never uses the formula. Theorem 4 is tested symbolically: each minor is expanded as a polynomial in the seed entries and the rank of the coefficient matrix is computed.

2.  **Run the verification.**

        $ python3 verify_orbit_sketch.py
        A1a  Proposition 1 (i), zero output ...: 53972 cases, mismatches: 0
        A1b  Proposition 1 (ii), exact separation ...: 17325 cases, mismatches: 0
        A2a  Proposition 2 (1)-(4), generating function ...: 357227 cases, mismatches: 0
        A2b  Proposition 2 (5), readout law ...: 14235 cases, mismatches: 0
        B4   Theorem 4, the C(n,k) minors ... (7173 nonderogatory Z): 19191 cases, mismatches: 0
        B5a  Theorem 5 (i), ... nonzero and homogeneous of degree k: 38382 cases, mismatches: 0
        B5b  Theorem 5 (ii), ... (444 derogatory Z): 444 cases, mismatches: 0
        C5   Theorem 5 (i), at most k/|S| of the seeds ...: 302 cases, mismatches: 0
        C6   Theorem 6, at most r(r+1)/|S| ...: 404 cases, mismatches: 0
        D7a  Theorem 7 (i), ... every Z, every subspace: 26388 cases, mismatches: 0
        D7c  Theorem 7 (iii), no factor of degree below k ...: 15676 cases, mismatches: 0
        D8a  Theorem 8 (i), two-sided bound for each minor ...: 1894 cases, mismatches: 0
        D8b  Theorem 8 (ii), linear bound 2r/(q-1) ...: 142 cases, mismatches: 0
        E9a  Proposition 9, ... (q-1)^r q^(r-1) sequences: 22 cases, mismatches: 0
        F10  Proposition 10, number of seeds injective on W ...: 14872 cases, mismatches: 0
        G11  Proposition 11, modulo N ...: 1940 cases, mismatches: 0
        H12a Proposition 12 (1), repeated blocks ...: 4865 cases, mismatches: 0
        H13  Section 9, Z = transpose of the companion matrix ...: 361 cases, mismatches: 0
        X4   F_4, F_8, F_9: Theorem 4, the minors are independent: 2484 cases, mismatches: 0
        X8   F_4, F_8, F_9: Theorem 8 (ii), linear bound: 24 cases, mismatches: 0
        L4   first proof of Theorem 4: lowest weight w(I), ...: 8611 cases, mismatches: 0
        RESULT: every claim confirmed

    The full run reports 35 checks. A number after the file name draws different random cases (`python3 verify_orbit_sketch.py 12345`); some counts then change.

3.  **Run the applications.** Each part solves a problem with a random Krylov matrix and checks the outcome against the theorems. Small cases are enumerated in full. Larger ones are sampled, and a sampled check passes when the count is within six standard deviations of the stated value or bound.

        $ python3 orbit_sketch_applications.py
        1. THE RANK OF A MATRIX, WITHOUT PIVOTING  (Theorems 5 (ii), 6 and 8)
           ...
           check: irreducible modulus, r = 16: failures within 2r/(q-1) -- ok
           check: repeated blocks, r = 16 > n/2: the rank is never found (Theorem 5 (ii)) -- ok
        2. A k-ROW SKETCH THAT KEEPS A k-DIMENSIONAL SUBSPACE  (Theorems 5 (i) and 7)
           ...
        3. FINGERPRINTS  (Proposition 1, Corollary 13)
           ...
        4. A RECURRENCE READ FROM ONE PROJECTION  (Proposition 2, Corollary 3)
           ...
        RESULT: every application check passed

    It runs 38 checks.

4.  **Run the checks of version 4.** The third file tests Corollaries 14 and 15 and Theorem 16.

        $ python3 orbit_sketch_recovery.py
        1. WHICH f?  f-CIRCULANT MATRICES WITH A COUNTING BOUND  (Corollary 14)
           check: the criterion for t^n - f ... agrees with a direct test in 1650 cases -- ok
           ...
        2. RANK AND EXACT RECOVERY FROM TWO SKETCHES  (Corollary 15)
           F_7, n = 54, rank 10, k = 10, modulus t^54 - 3, 150 matrices:
              one attempt:   rank found for 110   (the failure rate is proved to be below 0.333)
              six attempts:  rank found for 150   (the failure rate is proved to be below 0.0014)
           ...
        3. SEEDS ON A CURVE: ONE RANDOM FIELD ELEMENT  (Theorem 16)
           check: at most k(n-1) nonzero values of alpha fail, for every subspace (6675 cases) -- ok
           ...
        29 checks
        RESULT: every recovery check passed

    It runs 29 checks.

5.  **Run the checks of version 5.** The fourth file tests Section 12 of the proof and the items added to Corollary 15.

        $ python3 orbit_sketch_shift_circulant.py
        2. NONSINGULAR SEEDS  (Theorem 19)
           121 polynomials g over F_2, F_3, F_5 with n <= 5, 14077 subspaces in all.
           check: (i) at most (q^k - 1)(q^(n-k) - 1)/(q - 1) nonsingular seeds fail ... -- ok
        3. THE SHIFT: g = t^n, TRIANGULAR TOEPLITZ MATRICES  (Theorem 19 (iii), Proposition 21)
             q  n  k   uniform seeds   bound 2/q - q^(-1-j)   first entry 1   bound
             3  5  2   5/9             17/27                  4/9             4/9
             3  5  3   17/27           17/27                  4/9             4/9
           check: uniform seeds: the failure probability is at most 2/q - q^(-1-j) ... -- ok
        4. TWO SIDES  (Theorem 20, Proposition 21)
           check: first entries 1 (the preconditioner of Kaltofen and Saunders):
                  at most 2 (1 - q^(-j))/(q - 1) < 2/(q - 1) -- ok
        5. RECOVERY FROM TWO SKETCHES: MORE ROWS, AND A CHECK  (Corollary 15, items (iv) to (vi))
           ...
        44 checks
        RESULT: every check of the version 5 additions passed

    It runs 44 checks.

6.  **Run the first application of version 6.** The fifth file tests Section 13: general position, the nilpotent blocks, the solver and the sampler. Parts 1 to 5 try every multiplier, every matrix or every vector of each case.

        $ python3 orbit_sketch_small_fields.py
        1. GENERAL POSITION  (Theorem 23)
           73 pairs of subspaces over F_2, F_3, F_4, F_5, F_7, F_8, F_9; 23591 products h C
                 examined
           check: the sum of q^dim - 1 over all multipliers equals (q^a - 1)(q^b - 1) exactly
                 -- ok
           ...
        2. NO NILPOTENT BLOCKS  (Corollary 24), AND WHAT NO PRECONDITIONER CAN BEAT 
              (Proposition 25)
           ...
           check: the failure fraction is below 1/(q - 1) in every case -- ok
           ...
        4. THE SOLVER ON SMALL MATRICES, EVERY MULTIPLIER  (Theorem 26 (a))
           23875 solves with a prescribed multiplier; in 18778 of them A M_h had no nilpotent
                 block
           check: every answer returned satisfies A x = b -- ok
           check: an answer was returned whenever A M_h had no nilpotent block -- ok
           ...
        5. THE NULL-SPACE SAMPLER IS EXACTLY UNIFORM  (Theorem 26 (b))
           ...
           check: every null vector is produced exactly q^rank times: the output is uniform,
                 not approximately so -- ok
           ...
        7. LARGER INSTANCES
           (a) F_5, n = 512, modulus t^512 - 2.  One call = one product by A and one product in
                 K.
           ...
           check: A x = b holds for the matrices over F_5 -- ok
           ...
        34 checks
        RESULT: every check of the small-field application passed

    With `large` after the file name it solves a system of size 2,048 over F<sub>5</sub> and one of size 2,000 over F<sub>2</sub>; the output of our run is among the files.

7.  **Run the second application.** The sixth file tests Section 14 on every partition in a range.

        $ python3 orbit_sketch_jacobi_trudi.py
        1. THE DURFEE BOUND  (Proposition 27)
           every partition with lambda_1 + k - 1 <= 9 over F_2, <= 6 over F_3, <= 4 over F_5:
                 589 shapes, 208310 tuples
           check: the corank of J never exceeds the side D of the Durfee square -- ok
           check: the mean of (p^corank - 1)/(p - 1) equals p^-1 + ... + p^-D exactly, for
                 every shape -- ok
           check: P(det J = 0) <= p^-1 + ... + p^-D for every shape -- ok
           ...
        4. DISTINCT HOOK LENGTHS IN THE DURFEE SQUARE  (Proposition 28)
           check: all 262 shapes whose Durfee hook lengths are distinct have P = 1 -
                 prod_{i<=D}(1 - p^-i) exactly -- ok
           ...
        5. THE PUBLISHED CONJECTURE, AND A SHARPER FORM THAT IS FALSE
           ...
           check: the conjectured bound holds for all 589 shapes of part 1 (it is attained by
                 93 of them) -- ok
             lambda = (6,3,3,2,1) over F_2: P = 11/16, sharper form 43/64, conjectured bound
                   23003/32768
             lambda = (6,3,3,2,1) over F_3: P = 35/81, sharper form 313/729, conjectured bound
                   6295147/14348907
           ...
        15 checks
        RESULT: every check of the Jacobi-Trudi application passed

8.  **Run the checks of version 7.** The seventh file tests Section 15, on a fixed seed and sliding windows. Part 3 takes every subspace, every shift of a period and every nonzero seed of each case. Nothing in it tests Hypothesis S: that is an assumption, and Corollary 32 (a) and (b) rest on it.

        $ python3 orbit_sketch_sliding_windows.py
        1. COMPOUND RECURRENCE  (Proposition 29 (i))
           check: D satisfies the recurrence of the characteristic polynomial of C, of order
                 binomial(n, k) -- ok
           ...
        2. RUNS OF FAILING WINDOWS  (Proposition 29 (ii)-(iv) and the remark on the longest run)
           ...
           check: so no subspace fails N consecutive windows (tried: the subspace of the next
                 check, random ones) -- ok
           check: the common kernel of rows k-1, ..., n-2 fails the n - 1 windows 0, ..., n-2
                 and not window n-1 -- ok
           ...
        3. FINITE FIELDS, PRIMITIVE CHARACTERISTIC POLYNOMIAL  (Proposition 30 (i), (ii);
              Theorem 23)
           Every subspace of every dimension, every shift of one period, every nonzero seed.
           ...
           check: for each of the 3694 subspaces: failing shifts in a period = failing nonzero
                 seeds -- ok
           check: they number at most (q^k - 1)(q^(n-k) - 1)/(q - 1), the bound of Theorem 23
                 -- ok
           ...
        4. TRANSFER TO THE INTEGERS  (Proposition 30 (iii))
           ...
           check: every shift that fails over Q fails modulo p -- ok
           check: every block of p^n - 1 consecutive shifts has at most
                 (p^k-1)(p^(n-k)-1)/(p-1) failures -- ok
           ...
        5. CHARACTERISTIC ZERO  (Proposition 31)
           ...
           check: positive eigenvalues: the failing shifts are found completely, at most
                 (number of terms) - 1 -- ok
           ...
        6. THE SKOLEM PROBLEM INSIDE  (Corollary 32 (c))
           check: k = 1, companion matrix, seed e_1, W spanned by the initial values: D(m) is
                 the m-th term -- ok
           check: u(m+3) = 2u(m+2) - 4u(m+1) + 4u(m), u = 0, 0, 1, ...: zeros below 6000
                 exactly at 0, 1, 4, 6, 13, 52 -- ok
           Whether a sequence like the last one has a zero beyond the range searched is the
                 Skolem problem.
           Corollary 32 (a), (b) assumes that it can be decided (Hypothesis S); that is not
                 tested here.
        33 checks
        RESULT: every check of the sliding-window section passed

9.  **Run the benchmark of version 8.** The eighth file tests the predictions of Section 16 and measures seven families of multipliers, and since version 9 an eighth, the published preconditioner of Mulders (part 7). Parts 1 to 3 are exhaustive and compare integers. Parts 4 to 6 draw at random; a sampled prediction counts as refuted when the exact binomial tail of what was observed is below one in a million, which with 300 draws detects only large violations. A number after the file name changes the random choices.

        $ python3 orbit_sketch_benchmark.py
        1. EVERY PAIR OF SUBSPACES, EXACTLY  (Theorem 23, Proposition 34)
           check: no pair has more failing multipliers than (p^a - 1)(p^b - 1)/(p - 1)  [985110
                 pairs] -- ok
           check: a = 1: the two ends agree, and every pair has exactly p^b - 1 (Proposition 34
                 (i)) -- ok
           check: the mean over the pairs is kappa(p, n, a), as fractions (Proposition 34 (iv))
                 -- ok
           check: n = 2a: the largest share over the pairs is the bound itself (Proposition 34
                 (ii)) -- ok
           ...
        2. WHEN THE SOLVER ANSWERS  (Proposition 33)
           29284 runs, 22896 answered; then 912 runs with uniform matrices P as multipliers, 65
                 of them singular
           check: the solver answers exactly when b lies in the column space of (A M_h)^n -- ok
           ...
        3. MULTIPLIERS THAT FAIL ON SOME MATRIX, WHATEVER IS DRAWN  (Proposition 35)
           check: reducible modulus: a matrix on which EVERY unit multiplier leaves a nilpotent
                 block -- ok
           ...
        4. SEVEN FAMILIES OF MULTIPLIERS ON TEN MATRICES
           ...
           check: field: the failures are consistent with the bound of Theorem 23 on every
                 matrix -- ok
           check: field: consistent with the exact values for rank n-1 and for the scattered
                 pair -- ok
           check: dense: consistent with failure probability exactly kappa on every matrix -- ok
           check: circulant on the Laplacian of a path: every one fails when p divides n, and
                 none otherwise -- ok
           ...
        5. ALGORITHM S END TO END, WITH EVERY PRODUCT BY A COUNTED
           ...
           field: 1.10 rounds per multiplier (Theorem 26: at most 2.27 on average); 212
                 products per solve
           (Theorem 26: at most 582 on average); 1.11 multipliers per solve.
           check: every answer returned, by any family, satisfies A x = b -- ok
           ...
        6. THE SAMPLER, THE RANK, AND A CERTIFICATE FOR AN INCONSISTENT SYSTEM  (Theorem 26,
              Proposition 36)
           ...
           check: each system is settled by a solution or by a certificate, both verified, and
                 never by the wrong one -- ok
        47 checks
        RESULT: every check of the benchmark passed

    The same file takes a matrix of your own: one row on each line, with the prime after `p=`. The example supplied is the Laplacian of a path with 15 vertices. Over F<sub>3</sub> every circulant multiplier fails on it, because 3 divides 15 (P35), and the field multiplier fails with probability exactly 1/3 up to a term of order 3<sup>−15</sup> (P34).

        $ python3 orbit_sketch_benchmark.py matrix=orbit_sketch_benchmark_example.txt p=3
        A MATRIX OF YOUR OWN: orbit_sketch_benchmark_example.txt, read modulo 3
           n = 15, rank 14, rank of A^n 13: without a multiplier the solver answers one
                 right-hand side in 3
           in the column space.
           modulus of the field multiplier: 2 + t^2 + t^15; 300 draws for each family
             multiplier   answer probability   failing multipliers   prediction for the failing
                   share
             none              0.333                1 of 1           
             diagonal          0.725              107 of 300         
             sparse            0.703              118 of 300         
             shift             0.720              113 of 300         
             circulant         0.333              300 of 300         
             field             0.763               94 of 300         exactly 0.3333
                   (Proposition 34 (i))
             dense             0.774               88 of 300         exactly 0.3333
                   (Proposition 34 (iii))
           check: field: the failures are consistent with the bound of Theorem 23 -- ok
           check: field: consistent with the exact value for rank 1 or n - 1 -- ok
           check: dense: consistent with failure probability exactly kappa -- ok
        3 checks
        RESULT: every check of the benchmark passed

    Altering a formula in any of the eight scripts makes the matching check fail: two hundred and seventy-two such alterations were tried, and each was detected. Four more that change no formula under test passed and are not counted; Section 17 of the proof names them.

10. **Repeat the search over partitions.** A second C program enumerates every tuple for every partition in a larger range. `./jacobi_trudi_search 2 13` takes two seconds and already shows the shapes for which the sharper form fails; the recorded runs cover 139,860 shapes over F<sub>2</sub>, 2,223 over F<sub>3</sub>, 305 over F<sub>5</sub> and 78 over F<sub>7</sub>.

        $ cc -O2 -o jacobi_trudi_search jacobi_trudi_search.c
        $ ./jacobi_trudi_search 3 12
          sharper candidate fails: lambda = (6,3,3,2,1), D = 3: singular 25515 of 3^10
          sharper candidate fails: lambda = (6,3,3,1,1,1), D = 3: singular 76545 of 3^11
          sharper candidate fails: lambda = (7,5,4,3,2,2), D = 3: singular 228501 of 3^12
        field F_3, partitions with lambda_1 + k - 1 <= 12, 1 <= k <= 15, k <= lambda_1
          shapes: 2223   tuples enumerated: 676066755
          corank > Durfee size: 0 shapes   (Proposition 27(i) says 0)
          mean identity fails: 0 shapes   (Proposition 27(ii) says 0)
          P > p^-1 + ... + p^-D: 0 shapes   (Proposition 27(iii) says 0)
          distinct Durfee hook lengths: 411 shapes, of which P = 1 - prod_{i<=D}(1 - p^-i): 411
                  (Proposition 28 says all)
          conjectured bound, j = min(k, lambda_1): violated by 0 shapes, attained by 77
             of those that attain it, 77 have distinct Durfee hook lengths and D = j (the
                   shapes of Proposition 28)
          sharper candidate with j = D: violated by 3 shapes
        RESULT: Propositions 27 and 28 confirmed on every shape

11. **Repeat the exhaustive search.** The table of worst cases for the modulus *t*<sup>n</sup> comes from a short C program. `./shift_worst_case table 1` takes seconds, level 3 several minutes; single cases can be run by hand.

        $ cc -O2 -o shift_worst_case shift_worst_case.c
        $ ./shift_worst_case one 3 5 3
        p=3 n=5 k=3 modulus t^5: 1210 subspaces, 243 seeds, 162 nonsingular
           largest number of failing seeds: 153 of 243 = 0.629630
           largest number of failing nonsingular seeds: 72 of 162 = 0.444444

12. **Or check without our code.** Three short routines of your own suffice for Theorems 5, 6 and 8 and Proposition 1: a matrix product modulo *p*, a determinant modulo *p*, and a loop over all seeds. For Theorem 4, expand the minors of a small Krylov matrix by hand, as in the example below.

## Machine-checked in Lean

The main statements of Theorems 4 to 8 have formal proofs checked by the Lean 4 kernel, with no unproved steps and no axioms beyond Lean's three standard ones. Since version 9 so have Theorem 23, Corollary 24 and the algebraic parts of Theorem 26 (b) and of Propositions 33 to 36. The other results added in versions 4 to 8, among them Theorems 19 and 20 and all of Section 15, do not; for them the evidence is the written proofs and the test files. In the formal statements a nonderogatory matrix is one with a cyclic row vector, and probabilities are counts with denominators cleared.

**Covered.** Proposition 1: item (i) as an exact count, and item (ii). Theorem 4 (independent minors), by the second written proof. Theorem 5, both items. Theorem 6 in full, with the bounds *k*/\|*S*\| on one side, 2*k*/\|*S*\| for one leading minor and *r*(*r* + 1)/\|*S*\| for all of them. Theorem 7 for every matrix, and its item (iii). Theorem 8: the first bound of (i), and (ii), both the bound for one minor and the bound 1 − 2*r*/(*q* − 1). Earlier versions listed the bound for one minor as not formalized; it is, as the theorem `two_sided_bound_charpoly`. Proposition 10 (exact injectivity). Proposition 12, with item (1) for at most *m* rows. Corollary 13, items (1) and (3), for the transpose of a companion matrix.

**Added in version 9.** For a finite field *K* containing F<sub>q</sub> and subspaces *C*, *N* of it: Theorem 23, both the identity (as a count of pairs) and the bound; Corollary 24 for a linear map *A* of *K*, in the form “the kernel of *x* ↦ *A*(*hx*) meets its range for at most (\|*C*\| − 1)(\|*N*\| − 1)/(*q* − 1) values of *h*”; the lower bound and the exact count for a line of Proposition 34 (i), and the key step of 34 (ii). The algebra of the solver: *b* is annihilated by a polynomial in *B* with nonzero constant term exactly when it lies in the range of *B*<sup>n</sup>, and Wiedemann’s formula then solves *Bx* = *b* (Proposition 33); Theorem 26 (b) as a count; Proposition 35 (i); Proposition 36 (i). These are statements about linear maps and cardinalities. They carry the mathematics of the results; the passage to matrices and dimensions, and everything about the random choices of the algorithm (rounds, products, the law of the rank estimate), is not formalized.

**Not covered.** Proposition 2 and Corollary 3 (readout), Proposition 9 (the benchmark), Proposition 11 (the law modulo *N*), the regrouping of the sum in Theorem 7 (ii) by divisors, the first proof of Theorem 4, these results added in versions 4 to 8: Corollaries 14, 15, 17, 18, 22 and 32, Theorems 16, 19 and 20, Propositions 21, 25 and 27 to 31, and the parts of Theorem 26 and Propositions 33 to 36 not named above; the remarks of the proof, and the standard fact that a matrix whose minimal polynomial has degree *n* has a cyclic vector. Nothing formalized depends on any of these. Those up to version 6 are within reach of Lean and were left out for time. Of those of version 7, Proposition 31 rests on theorems that are not in the libraries, and Corollary 32 (a) and (b) rest on a hypothesis: a formal proof of them would be a proof from that hypothesis, not of it.

**What is trusted.** The kernel checks every proof again, those of the libraries included, so no library is trusted for the correctness of a proof. Three things are trusted. The Lean kernel in the version used, which is a release candidate (4.37.0-rc1) because the pinned TauCeti requires it. The definitions that occur in the statements: they come from Mathlib and from the project's own files, except the companion matrix, which is defined in TauCeti. And that the formal statements say what this page says; they are short, and the README in the zip maps each one to the proof. TauCeti is a younger and less reviewed library than Mathlib, and four of the five theorems used as black boxes come from it: Jacobi's bialternant formula, the Cauchy–Binet formula, the alternating sum over subspaces and the characteristic polynomial of a companion matrix. The fifth, the Schwartz–Zippel lemma, is in Mathlib. The axiom check covers these five as well.

    $ lake exe cache get && lake build
    $ lake env lean Check.lean
    'OrbitSketch.separation_law' depends on axioms: [propext, Classical.choice, Quot.sound]
    'OrbitSketch.linear_bound_charpoly' depends on axioms: [propext, Classical.choice, Quot.sound]
    'OrbitSketch.card_injective_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
    ...   (98 lines, all ending the same way)

For version 5 the project was built again and the axiom check run again; its output is identical to the file in the archive. Versions 6, 7 and 8 added no formal proofs; version 9 added 23 theorems in two files, and the whole project was built and audited again. The project pins Lean 4.37.0-rc1, TauCeti at commit 2fb1468c and the Mathlib commit that TauCeti pins. If the Mathlib build cache cannot be reached, `lake build` compiles Mathlib and part of TauCeti from source; in our run that took about 40 minutes on two cores.

## An example to check by hand

*q* = 2, *n* = 3, and *Z* the transpose of the companion matrix of *g* = *t*<sup>3</sup> + *t* + 1, which is irreducible. A seed is three bits *s*<sub>1</sub>*s*<sub>2</sub>*s*<sub>3</sub>.

    Z = 0 1 0        s    = (s1,  s2,       s3)
        0 0 1        s·Z  = (s3,  s1 + s3,  s2)
        1 1 0

The Krylov matrix with two rows has the rows *s* and *s·Z*. Its three minors are

    columns 1,2:  s1² + s1·s3 + s2·s3
    columns 1,3:  s1·s2 + s3²
    columns 2,3:  s2² + s1·s3 + s3²

The monomials *s*<sub>1</sub><sup>2</sup>, *s*<sub>1</sub>*s*<sub>2</sub> and *s*<sub>2</sub><sup>2</sup> each occur in one minor only, so no combination of the minors vanishes: this is Theorem 4. Give *s*<sub>1</sub>, *s*<sub>2</sub>, *s*<sub>3</sub> the weights 0, 1, 2. Then the terms of lowest weight are *s*<sub>1</sub><sup>2</sup>, *s*<sub>1</sub>*s*<sub>2</sub> and *s*<sub>2</sub><sup>2</sup> + *s*<sub>1</sub>*s*<sub>3</sub>, which are the minors for the modulus *t*<sup>3</sup>: the first proof in miniature.

The input *x* = (1, 0, 0) has outputs (*s*<sub>1</sub>, *s*<sub>3</sub>), which are zero for 2 of the 8 seeds: 2<sup>−2</sup>, as in Proposition 1.

On the subspace spanned by the first two coordinates it fails exactly when the first minor vanishes: for the seeds 000, 001, 010 and 101. Theorem 7 (iii) of the proof allows at most 6.

By contrast, for *Z* the identity the two rows are equal and every minor is zero: the identity is derogatory, with *d* = 1.

## New in version 9: the context of similar tools, and more formal proofs

Two things were supplied after version 8: the full report of Mulders (ETH Zürich, 2000), which version 8 knew only from its abstract, and the source of SpaSM, a direct sparse solver. Version 9 rewrites the paper where they bear on it, measures the multiplier of Mulders beside ours, and extends the Lean formalization. No result is renumbered and no statement of a result is changed.

- **What is not ours.** The reduction on which the solver of Theorem 26 rests is in the report of Mulders: put a multiplier *P* on one side so that *AP* has no nilpotent Jordan block of size above 1; then Wiedemann’s method solves the system without knowledge of the rank, over a field of any size. He calls such a *P* a good preconditioner and credits the two basic lemmas to Villard. Versions 6 to 8 reached the same reduction without knowing his and did not attribute it. The paper now does, in the abstract, the introduction, Section 13 and the notes.
- **What is ours within it.** A different good preconditioner: one multiplication in the field with *q*<sup>n</sup> elements. It takes *n* random elements where his takes two sparse random matrices; the multipliers that fail are counted exactly, so the failure probability is below 1/(*q* − 1) where his proved bound is 31/32; and the sample of the null space is exactly uniform, where his is random “in some sense”. “Not located” is now claimed for these and not for the reduction.
- **Where his method is ahead.** It has a proof over F<sub>2</sub> itself; ours needs the extension to F<sub>4</sub>, at two products for one. It needs no irreducible polynomial of degree *n*. It treats systems over the integers. The cost of a product is of the same order as ours up to logarithmic factors, so the gain of our multiplier is in the count of random elements, in the constants and in the exactness of the statements, not in the order of the cost.
- **Two of our propositions, placed.** Proposition 33 extends his Lemma 2.1 from good products to all products. Proposition 36 (i) is his Lemma 4.5 with an exact probability. A multiplier does not fail on *A*, in our sense, exactly when rank(*APA*) = rank(*A*), which is exactly his definition of a good preconditioner; the benchmark tests this on every draw.
- **Measured side by side (part 7 of the benchmark).** His preconditioner, with entries 0 and 1 and *λ* = 3 as in his algorithm, is an eighth family under the same solver and the same figure of merit. His lemmas held on all 800 draws of the exhaustive part. **Over F<sub>2</sub> his multiplier had the higher answer probability on the matrix built against ours, at every size tried, and the lower one on the nine other matrices.** Over F<sub>3</sub> and F<sub>5</sub> the two were close, ours ahead on most matrices. Our route through F<sub>4</sub> was above both on every matrix over F<sub>2</sub>, at twice the cost for a product. At these sizes his matrices are half full, not sparse, so the measurement compares the two as multipliers and says nothing about cost for large *n*.
- **Direct solvers.** Where a sparse matrix can be stored and eliminated, sparse Gaussian elimination is the usual tool; SpaSM is such a library, for odd primes of word size. The methods of this paper are black-box methods, for matrices too large for that or given only as a procedure. The paper counts products and random elements and makes no claim about time. A comparison in time was considered and not made: it needs compiled implementations of each method with real field arithmetic and matrices from applications, and SpaSM does not cover *p* = 2, the case that motivates Section 13.
- **Formal proofs.** Two new Lean files, 23 theorems: Theorem 23 (the identity and the bound), Corollary 24, the exact count of Proposition 34 (i) and the key step of 34 (ii), the algebra of Proposition 33, Theorem 26 (b) as a count, Proposition 35 (i) and Proposition 36 (i). The project now has 116 theorems, no unproved step, and only Lean’s three standard axioms. What is formalized is the mathematics as statements about linear maps and cardinalities; the random choices of the algorithm are not.
- **Not done.** The journal version of Mulders’s paper was not seen; statements about his work are from the report. Giesbrecht, Lobo and Saunders (1998) was not read. SpaSM was read, not built or run. Nothing is timed.

<!-- -->

    Measured. Smallest and largest answer probability over ten matrices, n = 12, 300 draws
    (long: n = 16, 1000 draws).
               field (ours)      dense             ours via F_4      Mulders          
    F_2        0.384 to 0.681    0.506 to 0.703    0.716 to 0.823    0.358 to 0.524   
    F_3        0.629 to 0.764    0.651 to 0.764    -                 0.577 to 0.697   
    F_5        0.786 to 0.862    0.765 to 0.844    -                 0.698 to 0.802   
    F_2 long   0.336 to 0.680    0.499 to 0.675    0.745 to 0.815    0.381 to 0.523   
    F_3 long   0.637 to 0.771    0.663 to 0.776    -                 0.587 to 0.687   
    F_5 long   0.793 to 0.964    0.772 to 0.849    -                 0.745 to 0.809   

    Measured. The matrix built against our multiplier, over F_2, 100 draws for each size:
    answer probability, and the number of multipliers that failed.
       n    field (ours)       Mulders
      12    0.368   98         0.553   65
      16    0.304   99         0.507   68
      20    0.332  100         0.485   72
      24    0.313  100         0.486   72

## New in version 8: the solver as a claim that can be tested

Version 8 was asked to expand Theorems 23 to 26 and to put the application of version 6 in a form that can be evaluated by measurement, without leaning on the literature. Version 6 had compared the solver with other methods through figures quoted from papers that were read in part. This section replaces that by statements a test can refute and by one program that anyone can run. It keeps apart what is proved, what is measured and what is only observed.

- **The figure of merit (P33, proved).** With any multiplier *P* the solver answers exactly the right-hand sides in the column space of (*AP*)<sup>n</sup>. So the chance that one multiplier leads to an answer, the *answer probability*, is fixed by ranks. It can be computed exactly for small cases and estimated by drawing multipliers, and it does not depend on how a solver is programmed.
- **Exact values (P34, proved).** On a matrix of rank 1 or *n* − 1 exactly *q*<sup>n−1</sup> − 1 of the *q*<sup>n</sup> − 1 multipliers fail. An explicit pair of subspaces attains the bound of T23 for every even *n*, so the constant 1/(*q* − 1) cannot be improved. A uniform invertible matrix fails with probability exactly *κ* on every matrix, and on average over all matrices of a rank our multiplier fails exactly as often.
- **Why the modulus must be irreducible (P35, proved).** Multipliers that share an invariant subspace fail together on some matrix. That rules out multiplication modulo a reducible polynomial, so the circulants and the triangular Toeplitz matrices, and diagonal matrices. The Laplacian of a graph is a natural case: a circulant multiplier changes nothing on it.
- **Systems without a solution (P36, proved).** A random left null vector certifies that there is no solution, with probability 1 − 1/*q* for each try. With the sampler of T26 every system is settled by a verified solution or a verified certificate.
- **The benchmark.** One file of plain Python. Seven families of multipliers, each used alone on the right: none, diagonal, sparse, triangular Toeplitz, circulant, multiplication in the large field (ours), and a uniform invertible matrix; for matrices over F<sub>2</sub> also the route through F<sub>4</sub>. One solver for all of them, with every product by the matrix counted. Ten test matrices, three of them built against particular families. Every figure is computed by the file; none is quoted.
- **What was measured, including what does not favour our multiplier.** All 47 checks passed, with five seeds and in the long run. The exact predictions held in every exhaustive case (985,110 pairs of subspaces; 29,284 runs of the solver). Neither our multiplier nor a uniform invertible matrix was better throughout: over F<sub>2</sub> ours was lower on the matrix built against it (0.362 against 0.481) and higher on two structured matrices. **A circulant multiplier, which costs the same, did as well as ours on the matrices that were not built against it**, and it answered every end-to-end solve; it failed every time on its own witness and on the Laplacian when the characteristic divides the size. So what the irreducible modulus adds is the guarantee, not a better typical case. No multiplier, a diagonal one and a triangular one answered nothing on nilpotent matrices. End to end over F<sub>5</sub> with *n* = 64 our multiplier used 1.11 multipliers and 212 products for a solve on average, against the proved bound 582: the bounds of T26 are loose by more than a factor of two.
- **The field with two elements.** The route with a proof goes through F<sub>4</sub> and pays two products for one. Used over F<sub>2</sub> directly, with no proof, our multiplier had answer probabilities between 0.362 and 0.675, against 0.744 to 0.808 through F<sub>4</sub>. Counting the doubled products, **the route with a proof was not the cheaper one in these measurements**; what it adds is a bound that holds for every matrix.
- **Observed, not proved.** On the matrix built against our multiplier the lost rank follows a geometric law closely, which would make the answer probability tend to 1 − *q*/(*q*<sup>2</sup> − 1): one third over F<sub>2</sub>. The least answer probability of our multiplier for *q* ≥ 3 is not known, and over F<sub>2</sub> without the extension nothing is proved.
- **What this evaluation does not do.** It measures multipliers that are defined in the paper, each used alone. It does not reproduce any published algorithm, which combine multipliers, use both sides, the transpose or blocks; so it says nothing about them, and the comparison of version 6 with the literature is no stronger than it was. A certified solver for sparse systems over small fields by Mulders came to our notice in this round; it was read in full for version 9, and his preconditioner is now measured (see the section on version 9). The fields are F<sub>2</sub>, F<sub>3</sub> and F<sub>5</sub>, the sizes are small because everything is plain Python, nothing is timed, and the sampled tests detect only large violations. None of it is machine-checked.

<!-- -->

    Measured. The answer probability of each family of multipliers: the smallest and the largest
    value over ten matrices, n = 12 and 300 draws for each matrix (long: n = 16, 1000 draws).
                      none     diagonal sparse   shift    circul.  field    dense    via F_4  
    F_2 smallest      0.000    0.000    0.145    0.000    0.192    0.362    0.481    0.744    
    F_2 largest       1.000    1.000    0.674    1.000    0.670    0.675    0.716    0.808    
    F_3 smallest      0.000    0.000    0.082    0.000    0.249    0.636    0.628    -        
    F_3 largest       1.000    1.000    0.801    1.000    0.783    0.755    0.773    -        
    F_5 smallest      0.000    0.000    0.044    0.000    0.167    0.765    0.779    -        
    F_5 largest       1.000    1.000    0.879    1.000    1.000    0.853    0.847    -        
    F_2 long smallest 0.000    0.000    0.062    0.000    0.002    0.335    0.485    0.742    
    F_2 long largest  1.000    1.000    0.677    1.000    0.673    0.676    0.679    0.812    
    F_3 long smallest 0.000    0.000    0.020    0.000    0.250    0.622    0.650    -        
    F_3 long largest  1.000    1.000    0.780    1.000    1.000    0.761    0.771    -        
    F_5 long smallest 0.000    0.000    0.008    0.000    0.162    0.802    0.796    -        
    F_5 long largest  1.000    1.000    0.869    1.000    1.000    0.962    0.844    -        

    Computed exactly, every multiplier. The matrix built against the field multiplier (P34): the
    share that fails is the bound of T23; the answer probability falls toward 1 - q/(q^2 - 1).
    That limit is observed, not proved.
      q   n   failing   answer probability   1 - q/(q^2-1)
      2   4   0.6000        0.6500             0.3333
      2   6   0.7778        0.5278             0.3333
      2   8   0.8824        0.4309             0.3333
      2  10   0.9394        0.3838             0.3333
      2  12   0.9692        0.3584             0.3333
      2  14   0.9845        0.3460             0.3333
      3   4   0.4000        0.7111             0.6250
      3   6   0.4643        0.6567             0.6250
      3   8   0.4878        0.6357             0.6250
      3  10   0.4959        0.6287             0.6250
      5   4   0.2308        0.8092             0.7917
      5   6   0.2460        0.7953             0.7917

    Computed exactly, every pair of subspaces of dimensions a and n - a. The largest share of
    failing multipliers equals the bound when n = 2a and is below it in the other cases listed.
      q   n   a    pairs    largest   bound of T23   mean (kappa)
      2   4   2        49   0.6000    0.6000         0.5429
      2   5   2       525   0.6129    0.6774         0.5871
      2   6   2     4,805   0.6190    0.7143         0.6068
      2   6   3    24,025   0.7778    0.7778         0.6330
      2   7   2    41,013   0.6220    0.7323         0.6160
      2   7   3   908,145   0.7165    0.8268         0.6532
      2   8   2   338,709   0.6235    0.7412         0.6206
      3   4   2       169   0.4000    0.4000         0.3769
      3   5   2     5,200   0.4050    0.4298         0.3975
      5   4   2       961   0.2308    0.2308         0.2246

The figures are those printed by the eighth test file; the rows marked long, the rows with *n* = 14 and (3, 10) of the second table and the row (2, 8) of the third are from its long run. In the first table a diagonal multiplier over F<sub>2</sub> is the identity, and in the last column a product by the matrix costs two products over F<sub>2</sub>.

## New in version 7: a fixed seed, a sliding window, and the Skolem problem

Version 7 was asked to add one assumption and to see what follows from it: an effective solution of the Skolem problem, of which a formal statement, without a proof, was supplied to the author. This section keeps three things apart: what is proved, what is only observed in computations, and what is assumed. The assumption is used in one corollary. We found no application that it makes possible.

- **The setting.** Keep one seed *s* and read the Krylov sequence through a moving window: the *k* rows *sZ*<sup>m</sup>, …, *sZ*<sup>m+k−1</sup>. For a subspace *W* of dimension *k*, at which shifts *m* does the window fail to be injective on *W*? In the language of linear systems these are the times at which *k* consecutive readings of one sensor do not determine a state that is known to lie in *W*.
- **Proved, over every field (P29).** The determinants of the windows form a linear recurrence sequence whose order *N* is the binomial coefficient of *n* and *k*. If the products of *k* eigenvalues are distinct and nonzero and the seed is cyclic, no subspace fails *N* consecutive windows, and some subspace fails *n* − 1.
- **Proved, over finite fields (P30).** With a primitive characteristic polynomial the windows of one period are the sketches of all nonzero seeds, each once. So the count of T23 holds for consecutive windows of a single sequence, with no random choice: at most (*q*<sup>k</sup> − 1)(*q*<sup>n−k</sup> − 1)/(*q* − 1) of any *q*<sup>n</sup> − 1 consecutive windows fail. For integer data the same count holds modulo a prime at which the characteristic polynomial is primitive.
- **From known theorems, in characteristic zero (P31).** The failing shifts form a finite set together with finitely many arithmetic progressions (Skolem, Mahler and Lech). If no quotient of two products of *k* eigenvalues is a root of unity and the seed is cyclic, they are finite in number, at most exp((6*N*)<sup>3N</sup>) (Evertse, Schlickewei and Schmidt, 2002). With positive eigenvalues there are at most *N* − 1, and they can be found.
- **Assumed: Hypothesis S, and what it adds (C32).** Those theorems say how many windows fail and not where. To decide whether a linear recurrence sequence has a zero is the Skolem problem. It is open: decidable up to order 4, and not known for integer sequences of order 5 (Bacik, 2025). Hypothesis S is an effective solution of it. **The paper does not prove it, and we have seen no proof of it.** Under it, the failing shifts of integer data can be computed, and in the case with finitely many failures every window beyond an explicit bound is injective on *W*.
- **Why an assumption of this size is needed.** Without any hypothesis, the question whether every window is injective on *W* can be decided exactly when the Skolem problem for integer sequences can, and for *k* = 1 the two are the same problem. This is the known relation between the Skolem problem and the Orbit Problem (Chonev, Ouaknine and Worrell, 2016).
- **Observed, not proved.** The greatest number of consecutive windows that can fail lies between *n* − 1 and *N* − 1 and is not determined in general. The table below gives it for some small cases.
- **What it does not give.** An application. A good seed for given data is found more cheaply without the hypothesis: T16 gives *k*(*n* − 1) + 1 candidates of which one works, and one of any *N* consecutive windows works. The bounds in the supplied statement are far beyond computation. The hypothesis is about sequences of integers, so it has no bearing on the results over finite fields, where every sequence is periodic. The supplied file is not among the materials, and the other statements that came with it are not used.

<!-- -->

    Proved (P30): the bound. Primitive characteristic polynomial over F_p; every subspace of
    dimension k and every shift of one period; the third count is the largest over the subspaces.
    The longest run is an observed value. What is proved is that it lies between n-1 and N-1.
      p   n   k   subspaces   period   most failing shifts   bound   longest run   n-1   N-1
      2   4   1       15        15             7                7         3          3     3
      2   4   2       35        15             9                9         5          3     5
      2   4   3       15        15             7                7         3          3     3
      2   6   1       63        63            31               31         5          5     5
      2   6   2      651        63            39               45        14          5    14
      2   6   3     1395        63            49               49        17          5    19
      2   6   4      651        63            39               45        14          5    14
      2   6   5       63        63            31               31         5          5     5
      3   4   1       40        80            26               26         3          3     3
      3   4   2      130        80            32               32         5          3     5
      3   4   3       40        80            26               26         3          3     3
      7   3   1       57       342            48               48         2          2     2
      7   3   2       57       342            48               48         2          2     2

    Observed, not proved. How often the longest run is 5 for n = 4, k = 2 (proved: 3 to 5).
      F_2:   2 primitive quartics, a run of 5 for   2 of them
      F_3:   8 primitive quartics, a run of 5 for   4 of them
      F_5:  48 primitive quartics, a run of 5 for  16 of them
      F_7: 160 primitive quartics, a run of 5 for  40 of them

    Proved and computed (P31). Z with the eigenvalues 2, 3, 5, 7 and a cyclic seed: every failing
    shift, with the largest term compared with the sum of the others to exclude later ones.
      k   planted shifts   all failing shifts   no failure from shift   terms   at most
      1   11               11                   12                      4       3
      2   3, 26            3, 26                48                      6       5
      3   13, 14, 29       13, 14, 29           30                      4       3
      k = 1: the line orthogonal to rows [6, 14, 19] fails at exactly [6, 14, 19]
      k = 3: planted [9, 14, 28], fails at exactly [9, 14, 28]

In the first table the bound is that of P30, the longest run is the greatest number of consecutive failing windows over all subspaces, and *N* is the binomial coefficient. The last two lines are for *k* = 1 and *k* = *n* − 1 with *n* − 1 prescribed shifts. The figures are those printed by the seventh test file.

## New in version 6: singular systems and null spaces over a small field

Version 6 was asked to show an application to a significant problem that only these methods can solve. We found no such problem, and the two applications below do not claim to be one. For this first one, other methods solve the same problem; what differs is the proved cost and the kind of guarantee. For the second, the result is a step toward an open conjecture and not a proof of it.

- **The problem.** Wiedemann's method solves *Ax* = *b* for a matrix that is given only as a program returning *Av*, which suits large sparse matrices. For a singular matrix it needs a preconditioner, and the property needed is that the product has no nilpotent Jordan block of size above 1. The preconditioners with a proof draw their random entries from a set that grows with *n*. Over a small field the sources we read therefore work in an extension field whose degree grows like log *n*, or use sparse random matrices at a cost of about *n* log<sup>2</sup> *n* for each product. The method of Mulders (2000) is of the second kind and needs no extension; the reduction used here is his (see the section on version 9). The number field sieve for integer factoring, whose matrices are over F<sub>2</sub>, is the application named in a recent report on the subject (Eberly, 2016), which expects a gain of a small factor over the methods that use other preconditioners or field extensions.
- **The multiplier.** For an irreducible modulus *g* of degree *n*, the full Krylov matrix is multiplication by a random element *h* of the field with *q*<sup>n</sup> elements. For nonzero *c* and *ν* exactly one *h* has *hc* = *ν*. Counting those pairs for a column space and a null space gives C24: at most a proportion 1/(*q* − 1) of the multipliers leaves a nilpotent block.
- **The solver.** Wiedemann's algorithm, run on *AM*<sub>h</sub>, with one change: when a minimal polynomial has zero constant term the multiplier is discarded. The algorithm keeps the relation *By* + *c* = *b* at every step and stops when *c* = 0, so an answer that is returned is always correct, and the null vectors *v* − solve(*Av*) are exactly uniform whatever the matrix.
- **How good the bound is.** For any multiplication by random invertible matrices, some matrix of rank *r* keeps a nilpotent block with probability at least a number *κ* (P25), and the bound of C24 is less than 1.14 times *κ* for *q* = 3, less than 1.08 times for *q* = 4, and closer for larger fields.
- **The field with two elements.** Over F<sub>2</sub> itself the count gives nothing, and by P25 no such preconditioner can remove the nilpotent blocks of every matrix with probability above 0.29 once *n* ≥ 18. The proved route is over F<sub>4</sub>: an extension of degree 2 where the other routes use a degree that grows like log *n*. In the tests the solver did work over F<sub>2</sub> directly, with 1.7 multipliers on average for *n* = 9, but we have no proof of a bound there.
- **What it does not do.** The multiplication in the large field costs about as much as a Toeplitz multiplier and more than a diagonal one. The modulus must be irreducible; binomials such as *t*<sup>512</sup> − 2 over F<sub>5</sub> or *t*<sup>729</sup> − *ω* over F<sub>4</sub> are, and a matrix of another size is padded with zeros. The rank is obtained only through null vectors. Nothing is claimed about speed in practice, where block versions of these methods are used. The count is classical and the step to C24 is short, so a specialist may know it; we did not find it in the sources read. None of this is machine-checked.

<!-- -->

    Solving a singular system, or sampling its null space: n x n black box of rank r over F_q.
    mu = cost of one product by A, M(m) = cost of multiplying polynomials of degree m.
    The first four rows are as stated in the sources, which were read in part.

    method                            field needed                 cost
    Wiedemann, as summarized in 1991  50 n^2 log n elements,       O(n log n) products,
                                      else an extension            O(n^2 log^2 n) operations
    rank first, then Toeplitz         a set well above n^2: rank   O(n) products,
      multipliers (1991, Thms 3, 4)   wrong up to 3n(n+1)/(2|S|)   O(n^2 log n loglog n) operations
    diagonal multipliers over an      at least 3n/eps elements     O(r mu log(n/eps)
      extension (Elsheikh 2017, 3.2)                                 + r^2 M(log(n/eps)))
    sparse multipliers                none                         O(r mu + r n log^2 n),
      (Elsheikh 2017, Cor. 3.1)                                      probability 1 - 1/n
    multiplication in the field with  none for q >= 3;             expected O(rho mu + rho M(n)),
      q^n elements (T26)              F_4 for q = 2                  rho >= r a known bound, else n

    Measured, part 2 of the fifth file: every nonzero multiplier h on every matrix of each case
       q   n   multipliers   smallest and largest failure   1/(q-1)    kappa for r = n/2 (P25)
       2   8      255        0.4980      0.6784           1.0000     0.6736
       3   6      728        0.3324      0.4478           0.5000     0.4190
       4   5     1023        0.2493      0.2962           0.3333     0.2934
       5   4      624        0.0385      0.2308           0.2500     0.2246
       7   3      342        0.1404      0.1404           0.1667     0.1404

    Larger instances, part 7. A call is one product by A with one multiplication in the large
    field; for the nilpotent matrices the count includes one failed attempt without a multiplier.
                                                       solves  multipliers  rounds    calls
    F_5, n = 512, modulus t^512 - 2
      the nilpotent Jordan block of size 512                3            3       3    5,624
      a sparse strictly triangular matrix (nilpotent)       3            3       3    5,624
      a sparse singular matrix, twelve zero columns         3            3       5    6,605
    a 700 x 700 matrix over F_2, solved over F_4 with the modulus t^729 - w
      a sparse strictly triangular matrix (nilpotent)       2            2       2    5,768
      a sparse singular matrix, fifteen zero columns        2            2       2    4,283
    with the word "large":
    F_5, n = 2048, modulus t^2048 - 2
      the nilpotent Jordan block of size 2048               3            5       6   34,806
      a sparse strictly triangular matrix (nilpotent)       3            4       4   26,615
    a 2000 x 2000 matrix over F_2, solved over F_4 with the modulus t^2187 - w
      a sparse strictly triangular matrix (nilpotent)       2            2       2   17,117
      a sparse singular matrix, fifteen zero columns        2            4       4   21,462

In the second table the last column is the value *κ* of P25 for *r* = *n*/2: no multiplication by random invertible matrices has a smaller failure probability on its worst matrix of that rank. The first four rows of the first table are the figures returned by our reading of the sources and were not rederived.

## New in version 6: Jacobi–Trudi determinants and the Durfee square

A Jacobi–Trudi determinant is a maximal minor of a unit triangular Toeplitz matrix, the Krylov matrix of the shift. Anzis, Chen, Gao, Kim, Li and Patrias ask how often it vanishes when the complete symmetric functions *h*<sub>1</sub>, *h*<sub>2</sub>, … are independent and uniform on F<sub>q</sub>, and conjecture the bound 1 − (1 − 1/*q*)···(1 − 1/*q*<sup>k</sup>) for a shape with *k* parts. Version 5 proved *q*<sup>−1</sup> + … + *q*<sup>−k</sup>.

- **The Durfee square.** Counting null vectors by their lowest degree gives the corank bound, the exact mean and the bound *q*<sup>−1</sup> + … + *q*<sup>−D</sup> of P27, with *D* the side of the largest square inside the diagram. *D* never exceeds the number of parts and is often much smaller.
- **Against the published bounds.** Inside the proof of their Theorem 5.5 the bound is 1/*q* + *N*(*N* − 1)/*q*<sup>2</sup> for the size *N* of a reduced matrix, which by its definition is *D*. P27 has *q*<sup>−2</sup> + … + *q*<sup>−D</sup> in place of *D*(*D* − 1)/*q*<sup>2</sup>.
- **Against the conjecture.** The bound of P27 is at most 1/((*q* − 1)(1 − *φ*(*q*))) times the conjectured one: a factor below 1.41, 1.14 and 1.08 for *q* = 2, 3, 4. That is not a proof of the conjecture.
- **An exact value.** When the hook lengths of the cells of the Durfee square are distinct, the probability is that of a uniform *D* × *D* matrix (P28). This contains the family for which Anzis and others prove that their bound is attained.
- **A sharper form is false.** P28 suggests putting *D* in place of *k* in the conjecture. For the shape (6, 3, 3, 2, 1), with *D* = 3, that fails: 704 of the 1,024 tuples over F<sub>2</sub> give a zero determinant where a uniform 3 × 3 matrix would give 688, and 25,515 of the 59,049 over F<sub>3</sub> where it would give 25,353. Over these two fields no shape with λ<sub>1</sub> + *k* − 1 below 10 fails.
- **The conjecture itself** holds for every shape computed: 139,860 shapes over F<sub>2</sub>, 2,223 over F<sub>3</sub>, 305 over F<sub>5</sub> and 78 over F<sub>7</sub>. In all of these cases the bound is attained exactly by the shapes of P28 whose Durfee square has side min(*k*, λ<sub>1</sub>). That is an observation, not a theorem.

<!-- -->

    P = probability that the Jacobi-Trudi determinant vanishes, over F_3 (every tuple enumerated)
      shape             D   exact P    Prop. 27     Cor. 22      1/p + D(D-1)/p^2   conjectured
      (4, 1, 1)         1   0.33333    0.33333      0.48148      0.33333            0.42936
      (3, 3)            2   0.33333    0.44444      0.44444      0.55556            0.40741
      (3, 2, 1)         2   0.33333    0.44444      0.48148      0.55556            0.42936
      (4, 2)            2   0.40741    0.44444      0.44444      0.55556            0.40741
      (4, 3, 1)         2   0.38272    0.44444      0.48148      0.55556            0.42936
      (3, 3, 2)         2   0.38272    0.44444      0.48148      0.55556            0.42936
      (4, 4, 1)         2   0.40741    0.44444      0.48148      0.55556            0.42936
      (2, 2, 2, 1)      2   0.40741    0.44444      0.44444      0.55556            0.40741
      (5, 2, 2)         2   0.40741    0.44444      0.48148      0.55556            0.42936

The columns are the exact probability, the bound of P27, the bound of version 5 (C22), the bound inside the proof of Theorem 5.5 of Anzis and others, and their conjectured bound in its symmetric form, with the smaller of the number of parts and the largest part.

## New in version 5: the Toeplitz matrices of 1991 get the linear bound

A review of version 4 asked for a corollary on the plain circulant and for the worst case of the modulus *t*<sup>n</sup>, which it called the open problem behind the comparison with the bound of 1991. The corollary is C18. The second question led to Theorems 19 and 20.

- **The count.** Write *h* for the polynomial of the seed. The sketch with *k* rows fails on a subspace exactly when *ch* lies in a fixed space *N* of dimension *n* − *k* for some nonzero polynomial *c* of degree below *k*. If *h* is invertible modulo the characteristic polynomial, the pair (*c*, *ch*) determines *h* up to the annihilator of *c*, and there are correspondingly fewer choices of *c*. Counting pairs gives at most (*q*<sup>k</sup> − 1)(*q*<sup>n−k</sup> − 1)/(*q* − 1) invertible seeds that fail, whatever *k*.
- **One side.** For *t*<sup>n</sup> a seed is invertible when its first entry is not zero. So a uniform seed fails with probability below 2/*q* and a seed with first entry 1 below 1/(*q* − 1), on every subspace of every dimension.
- **Two sides.** For unit triangular Toeplitz matrices on both sides, each leading minor fails with probability below 2/(*q* − 1) and the first *r* with probability below 2*r*/(*q* − 1). The bound of 1991 is *r*(*r* + 1)/*q*, and it is still the one quoted in a paper of 2026.
- **How sharp.** For the exchange matrix the first *r* minors are all nonzero with probability exactly (1 − 1/*q*)<sup>r</sup>. So no bound can be below about *r*/*q*, and 2*r*/(*q* − 1) is within a factor of about 2. On one side an explicit subspace fails with probability 2/*q* − 1/*q*<sup>3</sup>.
- **What it does not do.** The seeds must be uniform over a finite field: for a subset of a larger field the bound *r*(*r* + 1)/\|*S*\| stands. All *r* minors still need a field with more than about 1.44 *r* elements. Neither theorem is machine-checked. The exact worst cases remain open.

<!-- -->

    Largest failure probability over EVERY subspace of dimension k, modulus t^n,
    found by enumerating every subspace and every seed (bounds: Theorem 19)

     k   uniform seeds              bound         first entry 1            bound
     1   1/q                        2/q - 1/q^2   1/q                      1/q
     2   2/q - 1/q^2                2/q - 1/q^3   1/q + 1/q^2              1/q + 1/q^2
     3   2/q - 1/q^3                2/q - 1/q^4   3/4 (q=2), 37/81 (q=3)   1/q+1/q^2+1/q^3
     4   7/8 (q=2), 155/243 (q=3)   2/q - 1/q^5   25/32 (q=2)              1/q+ ... +1/q^4
     5   57/64 (q=2)                2/q - 1/q^6   not computed

    What each bound asks of the field for a success probability of 1/2
                                                                  field size    bits, r = 10^6
    all leading minors up to order r
      r(r+1)/|S|    any nonderogatory matrices (1991 for t^n)     2r(r+1)       41
      2r/(q-1)      no small factors (T8); unit Toeplitz (T20)    4r + 1        22
      lower bound   1 - (1-1/q)^r for one input (P21)             about 1.44 r  21
    the leading minor of order r alone
      2r/|S|        any nonderogatory matrices                    4r            22
      2r log n/|S|  butterfly networks (2002)                     4r log2(n)    27
      2/(q-1)       no small factors (T8); unit Toeplitz (T20)    5             3

The second table replaces a comparison in version 4 that set 22 bits against 41 and 27 although the three numbers answered different questions. For *k* ≤ 3 the examples of Proposition 21 attain the values of the first table for every *q*. That no subspace does worse is proved where the value meets the bound, and is otherwise a computed fact for the fields and sizes listed in the proof; the values for *k* = 4 and 5 are computed only.

## Featured application: a matrix of low rank from two sketches

An *n* × *n* matrix *A* of rank *r* has far fewer than *n*<sup>2</sup> degrees of freedom. Take two Krylov matrices with an irreducible modulus and keep *k* ≥ *r* rows of each: *L*, and the transpose *R* of the other. The sketches *LA* and *AR* hold 2*kn* numbers. If the small matrix *LAR* has rank *r*, then *A* = (*AR*<sub>J</sub>)(*L*<sub>I</sub>*AR*<sub>J</sub>)<sup>−1</sup>(*L*<sub>I</sub>*A*) exactly, and *r* is read off *LAR* (Corollary 15).

- **The chance does not depend on the size.** By Theorem 8 an attempt fails with probability below 2/(*q* − 1), whatever *n* and *r*.
- **An attempt can only err one way.** The rank of *LAR* never exceeds the rank of *A*. So the largest rank found in *t* attempts is right with probability above 1 − (2/(*q* − 1))<sup>t</sup>.
- **No growing field extension.** Proofs by the Schwartz–Zippel lemma need a field larger than the rank, which over a small field means an extension whose degree grows with *n*. Here a field of 5 elements gives one half for each attempt.
- **A few more rows do better than a larger field.** With *k* = *r* + *j* rows and columns an attempt fails with probability below 2*q*<sup>−j</sup>/(*q* − 1). That holds over F<sub>2</sub> itself, with no extension field.
- **A failed attempt can be caught.** It returns a matrix of too small a rank. Checking that this matrix reproduces both sketches costs no further product with *A*, and a failure passes the check only when both sketches are deficient.
- **The sketches are cheap with a binomial modulus.** For *g* = *t*<sup>n</sup> − *f* each row of *L* is the row before it shifted by one place, with the last entry returning in front multiplied by *f*. Corollary 14 says for which *f* the modulus is irreducible.

<!-- -->

    F_7, n = 54, rank 10, modulus t^54 - 3, 150 matrices     rank found   proved failure rate
    one attempt                                              110          below 0.333
    the largest rank of six attempts                         150          below 0.0014
    stored: 2 x 10 x 54 = 1080 numbers in place of 2916
    every matrix whose rank was found was rebuilt exactly

    F_5, n = 4, modulus t^4 - 2, all 390,625 pairs of seeds  rank found
    a matrix of rank 1                                       360,000
    a matrix of rank 2                                       230,400      proved: more than 195,312

    F_5, n = 4, modulus t^4 - 2, rank 2, all 390,625 pairs   fails        of which pass the check
    k = 2 rows and columns                                   140,625      12,025
    k = 3                                                    30,625       481

    F_2 itself, n = 8, rank 3, every pair of seeds: the proportion of failed attempts
    k = 3: 0.893   k = 4: 0.619   k = 5: 0.346   k = 6: 0.165   k = 7: 0.062   k = 8: 0.008

    F_13, n = 2048, modulus t^2048 - 2, rank 12, 30 matrices rank found
    k = 12                                                   24
    k = 15                                                   30

**Which *f*.** When *t*<sup>n</sup> − 1 has many factors of low degree the plain circulant, *f* = 1, does worse, and on some inputs the difference is real; when it has few, the circulant loses a factor of about 2 (C18). Over F<sub>5</sub> with *n* = 4, for an input built from two eigenvectors of the circulant, the minor of order 2 is nonzero for 160,000 of the 390,625 pairs of seeds with *f* = 1 and for 250,000 with *f* = 2, where *t*<sup>4</sup> − 2 is irreducible. On random inputs the two behave alike.

**One random element.** By Theorem 16 the *n* random entries of a seed can be replaced by one random field element, at the price of a factor *n* − 1 in the bound. The third file counts the bad values for every subspace of F<sub>11</sub><sup>3</sup> and 25 moduli: never more than *k*(*n* − 1), and exactly that many in some cases with *k* = 1 and *k* = 2.

**What this is not.** Computing the rank through a compressed matrix is the route of Kaltofen and Saunders (1991). Cheung, Kwok and Lau (2013) do it with sparse random combinations in time close to the number of nonzero entries. Both rely on the Schwartz–Zippel lemma and a large field. Over small fields the sparse matrices of Wiedemann already give this minor with a probability bounded below (Chen and others, 2002, Section 7). The factorization is the generalized Nyström, or skeleton, decomposition of numerical linear algebra, used here in exact arithmetic. We compared no running times, and this is not a faster rank algorithm. What this page adds is the guarantee: a field of four or more elements is enough, or any finite field with a few more rows than the rank.

## A second application: finding the rank without pivoting

Elimination that never exchanges rows or columns finds the rank *r* of a matrix *A* exactly when the leading minors of *A* of orders 1 to *r* are nonzero. Methods that cannot pivot need this property, among them the black-box methods built on Wiedemann's algorithm. Kaltofen and Saunders (1991) obtain it by multiplying *A* on each side by a random triangular Toeplitz matrix; each product with a vector costs one multiplication of polynomials.

- **The same construction with any modulus.** The Krylov matrix of the transpose of a companion matrix is multiplication by a random polynomial modulo *g*. The Toeplitz matrices of 1991 are the case *g* = *t*<sup>n</sup>, and the *f*-circulant matrices of Pan and Zhao (2017) the case *g* = *t*<sup>n</sup> − *f*. By Theorem 6 every modulus of degree *n* works, with the same guarantee 1 − *r*(*r* + 1)/\|*S*\|.
- **A smaller field is enough for the guarantee.** For all leading minors up to order *r*, success with probability 1/2 is guaranteed in a field of 4*r* + 1 elements, both for a modulus without factors of degree below *r* (Theorem 8) and for *t*<sup>n</sup> with first entries 1 (Theorem 20); the bound of 1991 needs 2*r*(*r* + 1) elements. For *r* = one million that is 22 bits for each field element against 41, and one input needs 21 (Proposition 21), so the answer is settled up to one bit. For the minor of order *r* alone a field of 5 elements is enough, against 4*r* elements by the Schwartz–Zippel lemma and about 4*r* log<sub>2</sub> *n* for butterfly networks (2002). Over a small field these sizes decide the degree of the extension field the method works in. The table in the section above sets the cases side by side.
- **A derogatory matrix cannot be used.** With a matrix made of two equal blocks the rank is never found once it exceeds the block size, as Theorem 5 says.

<!-- -->

    F_67, n = 24, rank 16, 150 trials for each line      rank found   guaranteed success rate
    modulus t^n, unit diagonal (Toeplitz, 1991)          108          at least 0.515 (Theorem 20)
    modulus t^n - 1 (circulant)                          119          none at this field size
    modulus irreducible of degree n                      119          at least 0.515
    two equal blocks of size n/2 (derogatory)              0          fails for every seed

**What this shows, and what it does not.** On random matrices the three nonderogatory moduli fail at about the same rate, close to 1 − (1 − 1/*q*)<sup>r</sup>. So the gain is in what is proved, not in what is observed on random inputs: for a modulus without small factors, and for the Toeplitz matrices of 1991, the guarantee is now within a factor of 2 of the observed rate. This is not a faster rank algorithm than those in the literature, nothing is claimed about numerical stability, and the statement about cost is the standard one and was not measured. Over F<sub>2</sub> and F<sub>3</sub> the two-sided bounds for the leading minors are of no use. For a single minor the difference between matrices is real: for a diagonal matrix one minor fails with probability exactly 1 − (1 − 1/*q*)<sup>k</sup> on a suitable subspace, about *k* times the bound for a matrix without small factors. The script checks this for every seed in small cases.

The same file runs three more problems. A sketch with *k* rows that keeps a *k*-dimensional subspace: *n* random symbols do about as well as the *kn* of a random matrix. Fingerprints of 64-bit strings: the collision rate is exactly 2<sup>−m</sup> for an irreducible modulus, while a circulant or Toeplitz-type modulus collides half the time on some differences. Wiedemann's recovery of a minimal polynomial from one projection, by the Berlekamp–Massey algorithm on 2*n* terms: the exact count over all 65,536 seeds.

## Status of each result

“Not located” means that no prior statement was found in the sources read. It is not a claim of novelty. A second search was made for version 3 after an independent review pointed to work by Pan and coauthors; it found three bodies of work that versions 1 and 2 did not cite, and they changed the status of Theorem 4 from “not located” to “extension”. For version 5 a second review named the sources of two arguments, the Wozencraft ensemble and the skeleton decomposition, and they are now credited. The searches for version 6 looked for preconditioners that remove nilpotent blocks over small fields, and for bounds on Jacobi–Trudi determinants. For version 7 the sources on the Skolem problem were read, to state correctly what is known without the hypothesis. For version 8 two things were looked up, the name of the extremal pair of Proposition 34 and certificates for systems without a solution; the second search found a paper of Mulders that the earlier versions did not cite. For version 9 its report version was read in full, and the status of Theorem 26 and of Propositions 33 and 36 was revised. In brackets: the number in versions 1 and 2.

- **Proposition 1, separation \[Theorem 1, Corollary 2\]. Known.** Eberly (2003), Lemmas 4.2 and 4.3. For an irreducible modulus it is the collision law of hashing by multiplication in a finite field.
- **Proposition 2, readout \[Theorem 3, Corollary 4\], and Corollary 3 \[Corollary 5\]. Known.** Niederreiter (1987), as quoted by Meidl and Özbudak (2009); Wiedemann (1986), Section VI; Kaltofen and Saunders (1991), Theorem 1. Exact two-sided and block versions: Harrison, Johnson and Saunders.
- **Theorem 4, independent minors \[Theorem 6\]. Extension.** For *t*<sup>n</sup>: Kaltofen and Saunders (1991), inside the proof of Theorem 2. The same statement for Hankel matrices: Kaltofen and Pan (1991), Theorem 2. For *t*<sup>n</sup> − *f* over the complex numbers, in the one-sided form of Theorem 5: Pan and Zhao (2017), Theorem 7.1. For a general nonderogatory *Z*: not located. The first proof is the 1991 argument with one added observation: reduction modulo the characteristic polynomial only adds terms of higher weight.
- **Theorem 5, criterion \[Theorems 7 and 8\]. Extension; the converse is elementary.** In the vocabulary of rank condensers it is a weak lossless rank extractor. The condenser of Gabizon and Raz and of Forbes and Shpilka is its diagonal case with the seed restricted to a curve: one random element instead of *n*, and about *nk* bad values instead of a fraction *k*/\|*S*\|.
- **Theorem 6, two-sided \[Theorem 9\]. Extension** of Kaltofen and Saunders (1991), Theorem 2, the case in which both matrices are the shift.
- **Theorem 7, one-sided counting bound \[Theorem 10, Corollary 11\]. Elementary:** a union bound over the lines of a subspace. For an irreducible modulus it is the counting argument of the Wozencraft ensemble of codes (Massey, 1963; Justesen, 1972; read in Shpilka, Section 4.1): a vector and its product by a field element determine that element. Not located as a statement about Krylov matrices.
- **Theorem 8, two-sided counting bound \[Theorem 12, Corollary 13\]. Not located.** Closest: Kaltofen and Saunders (1991), Theorem 2; Chen and others (2002), Theorem 6.3 (butterfly networks) and Proposition 7.2 (Wiedemann's sparse matrices, for small fields).
- **Proposition 9, benchmark \[Theorem 14\]. Known.** Niederreiter (1988); Kaltofen and Lobo (1996), Theorem 5, for the analogue with constant diagonals.
- **Proposition 10, exact injectivity \[Theorem 15\]. Elementary;** the formula was not located. It costs one term for each subspace of *W*, so it is a formula for small cases, used here to calibrate the bounds. Related counts: subspace profiles (Bender and others, 1992; Ram, 2026) and anti-invariant subspaces (Knüppel and Nielsen, 2003; Prasad and Ram).
- **Proposition 11 \[Theorem 16\] and Proposition 12 \[Theorem 17\]. Elementary or known.** Butson and Stewart (1955); Hayashi and Tsurumaru, Theorem 4.
- **Corollary 13, companion matrices \[Theorem 18\].** A corollary of the results above.
- **Corollary 14, binomial moduli \[new in version 4\]. Corollary** of Theorem 8 and of the classical criterion for irreducible binomials: Lidl and Niederreiter, *Finite Fields*, Theorem 3.75, as quoted by Heyman and Shparlinski. The test file checks the criterion directly in 1,650 cases.
- **Corollary 15, rank and recovery from two sketches \[version 4; the check and the bound for more rows are new in version 5\]. Elementary,** given Proposition 1 and Theorem 8. The factorization is the generalized Nyström, or skeleton, decomposition (Nakatsukasa, 2020, equation (3), who credits Clarkson and Woodruff, 2009). The route through a compressed matrix is that of Kaltofen and Saunders (1991) and of Cheung, Kwok and Lau (2013); the property is PreCondRxR of Chen and others (2002).
- **Theorem 16, seeds on a curve \[version 4\]. Extension** of Forbes and Shpilka, Theorem 4.1, which is the case of a diagonal matrix with another curve; the proof follows theirs. For other matrices: not located. Its lemma is the classical principal specialization of Schur polynomials (Stanley, *Enumerative Combinatorics* 2, Theorem 7.21.2, as quoted in two papers; the proof given is self-contained). **Corollary 17 \[new in version 5\]** restates it as a deterministic family, in the terms of Forbes and Guruswami, Definition 2.4.
- **Corollary 18, the circulant \[new in version 5\]. Corollary** of Theorems 7 and 8. A review of version 4 pointed out that Theorem 7 (ii) was proved and not used.
- **Theorem 19, nonsingular seeds \[new in version 5\]. Not located.** The count extends that of the Wozencraft ensemble from a field to the invertible elements of a quotient of the polynomial ring. Earlier bounds for the modulus *t*<sup>n</sup>: *k*/\|*S*\| (Theorem 5); for coordinate subspaces, 1/*q* + *N*(*N* − 1)/*q*<sup>2</sup> inside the proof of Theorem 5.5 of Anzis and others, where *N* is the size of a reduced matrix (the side of the Durfee square; see Proposition 27).
- **Theorem 20, two sides \[new in version 5\]. Not located.** In the literature the bound for unit triangular Toeplitz matrices is *r*(*r* + 1)/\|*S*\|: Kaltofen and Saunders (1991), Theorem 2, restated in 2026 by Mohapatra, Lemma 6.17. Kaltofen and Lobo (1996) note that the method is used over an extension field whose degree grows like log *n*.
- **Proposition 21, examples \[new in version 5\]. Elementary computations.** The values for small cases were found by enumeration; a review of version 4 had computed several of them independently, and the two sets of values agree.
- **Corollary 22, Jacobi–Trudi determinants \[new in version 5\]. Corollary** of Theorem 19; not located. Anzis and others conjecture the sharper bound 1 − (1 − 1/*q*)(1 − 1/*q*<sup>2</sup>)···(1 − 1/*q*<sup>k</sup>) (their Conjecture 5.10) and prove that it is attained for some shapes. The test file reproduces their exact values for hooks, rectangles, staircases and two other shapes.
- **Theorem 23, general position \[new in version 6\]. Elementary.** The count is that of the Wozencraft ensemble; Theorem 7 (iii) for an irreducible modulus is the case in which one subspace is spanned by coordinate vectors.
- **Corollary 24, no nilpotent blocks \[new in version 6\]. Corollary** of Theorem 23. As a preconditioner for black-box linear algebra: not located. The property is the one that sparse and diagonal preconditioners are used for by Chen and others (2002), Turner (2002), Eberly (2004) and Elsheikh (2017).
- **Proposition 25, a lower bound for every preconditioner \[new in version 6\]. Elementary:** an average over the matrices of a given rank.
- **Theorem 26, solver and sampler over a small field \[new in version 6\]. Not located in this form.** The solver is Wiedemann's (1986); the sampling argument is that of Kaltofen and Saunders (1991), Theorem 4; the law of the projections is Proposition 2. Other methods for the same problem: Kaltofen and Saunders (1991), Theorems 3 and 4; Eberly (2004); Elsheikh (2017), Chapter 3; Eberly (2016), who describes a proof for a sparse preconditioner over small fields as work in progress.
- **Proposition 27, the Durfee bound \[new in version 6\]. Not located.** Earlier general bound: 1/*q* + *N*(*N* − 1)/*q*<sup>2</sup>, inside the proof of Theorem 5.5 of Anzis and others. Conjectured bound: their Conjecture 5.10, which Dwivedi, Blasiak and Grinberg (2023) confirm for a family of staircase shapes.
- **Proposition 28, distinct hook lengths \[new in version 6\]. Elementary,** from Giambelli's formula. The triangular argument is Proposition 3.4 of Anzis and others, and their Proposition 5.9 is a special case.
- **Proposition 29, windows of one Krylov sequence \[new in version 7\]. Elementary:** the Cauchy–Binet formula and compound matrices. Not searched for separately.
- **Proposition 30, finite fields \[new in version 7\]. Elementary,** from Theorem 23.
- **Proposition 31, characteristic zero \[new in version 7\]. Known theorems applied** to the sequence of Proposition 29: Skolem, Mahler and Lech, in the form given by Bacik (2025); Evertse, Schlickewei and Schmidt (2002), Theorem 1.2. Item (iii), on positive eigenvalues, is elementary.
- **Corollary 32, failing shifts for integer data \[new in version 7\]. Conditional.** Parts (a) and (b) assume Hypothesis S, an effective solution of the Skolem problem; that problem is open, and the hypothesis is not proved in the paper. Part (c) is known as the relation between the Skolem problem and the Orbit Problem (Chonev, Ouaknine and Worrell, 2016).
- **Proposition 33, when the solver answers \[new in version 8\]. Elementary:** the Fitting decomposition and Proposition 2. Extends Lemma 2.1 of Mulders (2000), which is the case of a product without nilpotent blocks of size above 1.
- **Proposition 34, exact values of Theorem 23 \[new in version 8\]. Elementary.** The extremal pair is a member of a Desarguesian spread and a scattered subspace of the largest dimension (Lavrauw, 2016; Blokhuis and Lavrauw, 2000). As statements about a preconditioner: not located.
- **Proposition 35, multipliers with a common invariant subspace \[new in version 8\]. Elementary.** Not searched for separately.
- **Proposition 36, a solution or a certificate \[new in version 8\]. Elementary,** given Theorem 26. Known in substance: the certificate is Lemma 4.5 of Mulders (2000), who cites Giesbrecht, Lobo and Saunders (not read), and his Corollary 4.2 finds one with probability bounded below. Added: the exact probability 1/*q*.

## Related published work

- **Random preconditioners in exact linear algebra.** Kaltofen and Pan, Processor efficient parallel solution of linear systems over an abstract field (SPAA 1991), Theorem 2: Hankel matrices. Kaltofen and Saunders, On Wiedemann's method of solving sparse linear systems (AAECC-9, 1991), Theorems 1 and 2: triangular Toeplitz matrices. Chen, Eberly, Kaltofen, Saunders, Turner and Villard, Linear Algebra Appl. 343–344 (2002): Toeplitz, butterfly, diagonal and sparse preconditioners; no circulant matrices and no general modulus. Bostan, Jeannerod, Mouilleron and Schost, [arXiv:1703.03734](https://arxiv.org/abs/1703.03734): general companion matrices in the operators, triangular Toeplitz matrices as preconditioners. Cheung, Kwok and Lau, Fast matrix rank algorithms and applications, J. ACM 60 (2013), [arXiv:1203.6705](https://arxiv.org/abs/1203.6705): the rank through a compressed matrix.
- **Random multipliers in numerical linear algebra.** Pan and Zhao, Numerically safe Gaussian elimination with no pivoting, Linear Algebra Appl. 527 (2017), [arXiv:1501.05385](https://arxiv.org/abs/1501.05385), Theorem 7.1 and Corollary 7.1: *f*-circulant multipliers, nonsingular input, real or complex entries. Pan, Qian and Yan, Linear Algebra Appl. 481 (2015), [arXiv:1406.5802](https://arxiv.org/abs/1406.5802), Theorem 6.2: a circulant multiplier does not make elimination numerically safe for every input. Pan, Qian and Yan, [arXiv:1312.3805](https://arxiv.org/abs/1312.3805). This page says nothing about numerical stability.
- **Rank condensers.** Gabizon and Raz (2008), Lemma 6.1, as quoted by Forbes and Shpilka, [arXiv:1111.0663](https://arxiv.org/abs/1111.0663), Theorem 4.1. Forbes and Guruswami, [arXiv:1411.7455](https://arxiv.org/abs/1411.7455). Guo, [arXiv:2105.02908](https://arxiv.org/abs/2105.02908), Lemma 2.4. Guo, Raj, Shangguan and Zhang, [arXiv:2604.13431](https://arxiv.org/abs/2604.13431). Irreducible binomials: Heyman and Shparlinski, [arXiv:1504.01172](https://arxiv.org/abs/1504.01172), Lemma 6.
- **Krylov sequences.** Wiedemann, IEEE Trans. Inform. Theory 32 (1986), Section VI. Harrison, Johnson and Saunders, [arXiv:1412.5071](https://arxiv.org/abs/1412.5071). Kaltofen, Math. Comp. 64 (1995), and Villard (ISSAC 1997), on block projections. Brent, Gao and Lauder, Random Krylov spaces over finite fields (2003). Eberly (ISSAC 2003, ISSAC 2004). Niederreiter (EUROCRYPT 1988). Nonderogatory matrices are the rule over a finite field: Neumann and Praeger (1995), as quoted in [arXiv:1405.6609](https://arxiv.org/abs/1405.6609).
- **Exact formulas.** Coprime pairs of polynomials: García-Armas, Ghorpade and Ram, J. Combin. Theory Ser. A 118 (2011), Theorem 4.1. Möbius inversion on the lattice of subspaces: [arXiv:2207.01027](https://arxiv.org/abs/2207.01027), Theorem 2.17. Subspace profiles: Ram, Forum Math. Sigma 14 (2026), [arXiv:2309.16607](https://arxiv.org/abs/2309.16607); Prasad and Ram, [arXiv:2304.13947](https://arxiv.org/abs/2304.13947). Continued fractions over a finite field: Friesen and Hensley, Proc. Amer. Math. Soc. 124 (1996). Jacobi–Trudi determinants over finite fields, that is, minors of unit triangular Toeplitz matrices on coordinate subspaces: Anzis, Chen, Gao, Kim, Li and Patrias, [arXiv:1611.00216](https://arxiv.org/abs/1611.00216), Theorem 5.5, Proposition 5.9 and Conjecture 5.10.
- **Codes, hashing and low-rank approximation (added in version 5).** The Wozencraft ensemble: Massey, Threshold Decoding (1963), and Justesen, IEEE Trans. Inform. Theory 18 (1972), as cited by Shpilka, [arXiv:1110.6590](https://arxiv.org/abs/1110.6590), Section 4.1. Hashing with a shift register: Krawczyk, LFSR-based hashing and authentication (CRYPTO 1994), Section 3.2 and Theorem 8. Generalized Nyström approximation: Nakatsukasa, [arXiv:2009.11392](https://arxiv.org/abs/2009.11392). Randomized Lanczos algorithms: Eberly and Kaltofen (ISSAC 1997). Toeplitz matrices over finite fields: Kaltofen and Lobo (ISSAC 1996). The bound of 1991 as quoted in 2026: Mohapatra, [arXiv:2610.30907](https://arxiv.org/abs/2610.30907), Lemma 6.17.
- **Black-box linear algebra over small fields, and Jacobi–Trudi determinants (added in version 6).** Eberly, Black box linear algebra: extending Wiedemann's analysis of a sparse matrix preconditioner for computations over small fields, [arXiv:1607.04514](https://arxiv.org/abs/1607.04514). Eberly, Reliable Krylov-based algorithms for matrix null space and rank (ISSAC 2004), in its technical report version. Elsheikh, Smith normal form over local rings and related problems, PhD thesis, University of Waterloo (2017), Chapter 3. Turner, Black box linear algebra with the LinBox library, PhD thesis, North Carolina State University (2002). Giesbrecht, [arXiv:2607.05800](https://arxiv.org/abs/2607.05800), Lemma 5.1. Dwivedi, Blasiak and Grinberg, Multislant matrices and Jacobi–Trudi determinants over finite fields, [arXiv:2302.07239](https://arxiv.org/abs/2302.07239). Dwivedi and Grinberg, On the rank of Hankel matrices over finite fields, [arXiv:2109.05415](https://arxiv.org/abs/2109.05415).
- **The Skolem problem and the Orbit Problem (added in version 7).** Evertse, Schlickewei and Schmidt, Linear equations in variables which lie in a multiplicative group, Ann. of Math. 155 (2002), [arXiv:math/0409604](https://arxiv.org/abs/math/0409604), Theorem 1.2: a nondegenerate simple recurrence sequence of order *n* has at most exp((6*n*)<sup>3n</sup>) zeros. Bacik, Completing the picture for the Skolem Problem on order-4 linear recurrence sequences, TheoretiCS 4 (2025), [arXiv:2409.01221](https://arxiv.org/abs/2409.01221): decidability up to order 4, and the theorem of Skolem, Mahler and Lech as used here. Chonev, Ouaknine and Worrell, On the complexity of the Orbit Problem, J. ACM (2016), [arXiv:1303.2981](https://arxiv.org/abs/1303.2981): the Skolem problem is the Orbit Problem for a hyperplane. Bacik and Varonka, [arXiv:2601.18349](https://arxiv.org/abs/2601.18349).
- **Scattered subspaces, and certified solvers for sparse systems (added in version 8).** Lavrauw, Scattered spaces in Galois geometry, [arXiv:1512.05251](https://arxiv.org/abs/1512.05251) (2016): the definition of a scattered subspace and the largest dimension with respect to a Desarguesian spread, a theorem of Blokhuis and Lavrauw, Geom. Dedicata 81 (2000), which was not read. Mulders, Certified sparse linear system solving, J. Symbolic Comput. (2004), [doi:10.1016/j.jsc.2004.03.008](https://doi.org/10.1016/j.jsc.2004.03.008): report version: Technical Report 357, ETH Zürich, 2000, read in full for version 9. A one-sided sparse preconditioner after which Wiedemann’s method needs neither the rank nor a large field; good with probability at least 1/32 for entries 0 and 1; certificates of inconsistency; systems over a principal ideal domain. The reduction of Theorem 26 is his. Versions 6 to 8 did not cite or did not have it. The journal version was not seen. Giesbrecht, Lobo and Saunders, Certifying inconsistency of sparse linear systems: known by its title.
- **Direct sparse solvers (added in version 9).** SpaSM, a sparse direct solver modulo *p*, by Bouillaguet, Breust and Delaplace (software, GPL): sparse Gaussian elimination modulo a word-sized odd prime, with echelon forms, ranks, kernel bases, a PLUQ factorization and rank certificates. Its description and file list were read; it was not built or run. It is the neighbouring tool for matrices that can be stored, and the paper makes no comparison in time with it.
- **Composite moduli and repeated blocks.** Butson and Stewart, Systems of linear congruences (1955). Hayashi and Tsurumaru, [arXiv:1311.5322](https://arxiv.org/abs/1311.5322), Theorem 4.
- **Formal libraries.** Jacobi's bialternant formula in Lean: [TauCeti, Schur/Bialternant](https://taucetiproject.github.io/TauCeti/docs/TauCeti/RingTheory/MvPolynomial/Symmetric/Schur/Bialternant.html). The library: [github.com/TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti).

Kaltofen and Saunders (1991) was read in full. For version 4, Chen and others (2002), Pan and Zhao (2017), Forbes and Shpilka, and Cheung, Kwok and Lau (2013) were read as whole texts, in several passes; for version 5, Krawczyk, Shpilka (Section 4.1), Eberly and Kaltofen, Nakatsukasa, Anzis and others, and Kaltofen and Lobo were read with questions on the statements cited, while Massey, Justesen and Stanley are cited at second hand; for version 6, the two reports of Eberly, the theses of Elsheikh and Turner, Giesbrecht, and Dwivedi, Blasiak and Grinberg were read in part, with questions on the statements cited, and Sections 1 and 4 of Kaltofen and Saunders were read again; for version 7, Evertse, Schlickewei and Schmidt was read for its Theorem 1.2, Bacik and Chonev, Ouaknine and Worrell for their introductions, and Bacik and Varonka in its abstract, while the papers of Skolem, Mahler, Lech, Tijdeman, Mignotte and Shorey, Vereshchagin, and Berstel and Mignotte are cited at second hand; for version 8, Lavrauw was read for its definitions, its Theorem 3.6 and its Example 3.2, Blokhuis and Lavrauw is cited from it, and Giesbrecht, Lobo and Saunders is known from its title only; for version 9 the report of Mulders was read in full, from a copy supplied to the author; Kaltofen and Pan (1991) in the theorem cited; several of the others in their abstracts only. Most were read through a tool that answers targeted questions about a document, so extraction errors remain possible. The [literature notes](files/Orbit_sketch_literature.md) say for each source how it was read, and the proof repeats this after its references. A search cannot establish absence: the first one missed Pan and Zhao and Kaltofen and Pan.

## Declaration on the use of AI tools

The results were found with AARD, a prompting protocol in which a language model proposes candidate constructions, a fixed series of checks filters them, and the survivors are analysed recursively, ranked by how well they generalise or preserve stated arithmetic properties. The author used the language model Claude Mythos 5.2 (Anthropic) to run the protocol, to draft and revise the proofs and the text, to write and run the Lean formalization and the test files, and to search and read the literature. The author is responsible for the content.
