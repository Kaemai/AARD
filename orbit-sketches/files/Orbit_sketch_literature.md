# Literature notes for "Random Krylov matrices of a nonderogatory matrix"

Second literature search, 3 December 2026. It was made after an independent review of versions 1
and 2 named work by Pan and coauthors as missing context. These notes record, source by source,
what was read, how it was read, and how it bears on each result of version 3.

"Not located" means that a search and a reading found no statement. It is not a claim of novelty.

How a source was read is given with it:

- FULL: the text was read from beginning to end.
- PART: the named sections were read.
- ABSTRACT: only the abstract or the opening page.
- SNIPPET: only the passage returned by a search.
- LIST: taken from the reference list of another paper; not read.

Most PART readings were made through a tool that answers targeted questions about a document.
Theorem numbers and formulas were requested each time. Extraction errors remain possible, and a
reader who relies on a statement below should check it against the source.

Notation: `O_k(Z, s)` is the Krylov matrix with rows `s, sZ, ..., sZ^(k-1)`. For `Z` the transpose
of the companion matrix of `g`, the transpose of `O_n(Z, s)` is the matrix of multiplication by
`h = sum s_i t^(i-1)` modulo `g`.

## A. Random circulant and f-circulant multipliers (numerical linear algebra)

**A1. V. Y. Pan, L. Zhao, "Numerically safe Gaussian elimination with no pivoting",
Linear Algebra Appl. 527 (2017) 349-383; arXiv:1501.05385.** Read: PART (Section 7.1 and the
introduction, arXiv version).

- Theorem 7.1: `A` nonsingular `n x n`; `T` an f-circulant matrix whose first column consists of
  indeterminates `t_1..t_n`, with `f` a fixed complex number; `B = AT`. No leading minor of `B`
  vanishes identically in `t_1..t_n`.
- Corollary 7.1: with the first column drawn uniformly from a finite set `S`, elimination without
  pivoting is safe for `AT` with probability at least `1 - n(n-1)/(2|S|)`; with probability 1 for a
  Gaussian first column; the same for `TA` by transposition.
- Proof: a multilinear expansion of each leading minor, an order on index tuples and an induction.
- The paper is written over the real numbers and says that the complex case is a ready extension.
  It treats neither a general field, nor singular inputs of rank `r`, nor a modulus other than
  `t^n - f`. It recalls the one-sided Toeplitz multipliers of Kaltofen and Pan and the two-sided
  triangular Toeplitz multipliers of Kaltofen and Saunders.
- Relation. An f-circulant matrix with first column `v` is `h(C_g)` for `g = t^n - f`, that is,
  the transpose of `O_n(Z, v)` with `Z` the transpose of the companion matrix. So Theorem 7.1 is
  Theorem 5 (i) of version 3 for the moduli `t^n - f`, stated for a nonsingular input: the leading
  minor of order `l` of `AT` is `det(O_l(Z, v) B)` with `B` the transpose of the first `l` rows of
  `A`. Theorem 4 of version 3 (linear independence of all the minors) is formally stronger than
  this, because not every vector of coefficients is the vector of minors of a matrix.
- This is the paper that versions 1 and 2 missed. It changes the status of Theorem 4 from
  "not located" to "extension".

**A2. V. Y. Pan, G. Qian, X. Yan, "Random multipliers numerically stabilize Gaussian and block
Gaussian elimination: proofs and an extension to low-rank approximation",
Linear Algebra Appl. 481 (2015) 202-234; arXiv:1406.5802.** Read: PART (Section 6).

- Theorem 6.2 and Remark 6.1: elimination without pivoting fails numerically on the matrix of the
  discrete Fourier transform, and a Gaussian circulant multiplier is not expected to repair it.
- The paper says that no formal support was known for the good behaviour of circulant multipliers
  seen in tests, and cites Pan and Zhao for the exact statement.
- Relation: exact safety does not imply numerical safety. Version 3 claims nothing numerical.

**A3. V. Y. Pan, G. Qian, X. Yan, "Supporting GENP with random multipliers", arXiv:1312.3805.**
Read: ABSTRACT. Gaussian multipliers are proved to work; circulant multipliers are tested. This is
the paper the review named.

## B. Toeplitz, Hankel and butterfly preconditioners (exact linear algebra)

**B1. E. Kaltofen, V. Pan, "Processor efficient parallel solution of linear systems over an
abstract field", SPAA 1991, 180-191.** Read: PART (author's version; Theorem 2 and its proof).

- Theorem 2, credited there to B. D. Saunders: `A` nonsingular `n x n`, `H` a random `n x n`
  Hankel matrix with its `2n - 1` entries uniform on `S`. All leading principal minors of `AH` are
  nonzero with probability at least `1 - n(n+1)/(2 card S)`.
- Proof: the Cauchy-Binet formula; each minor of the first `i` columns of `H` has its own
  lexicographically lowest term, so these minors are linearly independent; then the
  Schwartz-Zippel lemma on the product of the leading minors.
- Relation: this is the mechanism of Theorem 4, for the Hankel family. Versions 1 and 2 did not
  cite it.

**B2. E. Kaltofen, B. D. Saunders, "On Wiedemann's method of solving sparse linear systems",
AAECC-9, LNCS 539 (1991) 29-38.** Read: FULL (author's version), in the first search and again.

- Theorem 2: two-sided unit triangular Toeplitz matrices, input of rank `r`, bound
  `1 - r(r+1)/card(S)`. Same mechanism: distinct lowest terms of the minors.
- Relation: Theorem 6 of version 3 is this theorem for any pair of nonderogatory matrices. The
  first proof of Theorem 4 is its lowest-term argument, with one observation added: reduction
  modulo the characteristic polynomial only adds terms of higher weight.

**B3. L. Chen, W. Eberly, E. Kaltofen, B. D. Saunders, W. J. Turner, G. Villard, "Efficient
matrix preconditioners for black box linear algebra", Linear Algebra Appl. 343-344 (2002)
119-146.** Read: PART (author's version; the theorems with probability bounds). The first search
had read it only through Turner's thesis.

- Theorem 5.3: `V A W U` with `V`, `W` unit lower triangular Toeplitz and `U` upper triangular
  Toeplitz; rank `r` and a squarefree minimal polynomial with probability at least
  `1 - (3n^2 + n)/|S|`; the part `r(r+1)/|S|` is the argument of Kaltofen and Saunders.
- Theorem 6.3: butterfly network, one side, at most `n ceil(log2 n)/2` random elements; the first
  `r` rows are independent with probability at least `1 - r ceil(log2 n)/|S|`.
- Theorems 4.2 to 4.7: diagonal preconditioners. Proposition 7.2 and Corollary 7.3: Wiedemann's
  sparse matrices, which work over small fields.
- Neither circulant matrices nor multiplication modulo a general polynomial occur.

**B4. A. Bostan, C.-P. Jeannerod, C. Mouilleron, E. Schost, "On matrices with displacement
structure: generalized operators and faster algorithms", SIAM J. Matrix Anal. Appl. (2017),
doi:10.1137/16M1062855; arXiv:1703.03734.** Read: PART (the regularization step).

- The displacement operators are built from general companion matrices, but the regularization
  (their Lemma 35) passes to the Hankel operator and uses unit triangular Toeplitz matrices with
  the bound `1 - r(r+1)/|S|` of Kaltofen and Saunders.
- Relation: a place where a preconditioner with a general modulus could have been stated, and was
  not.

## C. Rank condensers and subspace designs (theoretical computer science)

**C1. M. A. Forbes, A. Shpilka, "On identity testing of tensors, low-rank recovery and compressed
sensing", STOC 2012; arXiv:1111.0663.** Read: PART (Section 4).

- It quotes the lemma of Gabizon and Raz (2008, Lemma 6.1): for `M` of size `n x r` and rank `r`,
  the matrix with entries `alpha^(ij)` loses rank on `M` for at most `n r^2` values of `alpha`.
- Theorem 4.1: with `g` of multiplicative order at least `n` and entries `(g^i alpha)^j`,
  `0 <= i < r`, `0 <= j < n`, at most `nr - C(r+1, 2)` values of `alpha` lose rank.

**C2. Z. Guo, "Variety evasive subspace families", arXiv:2105.02908, Lemma 2.4**, credited there
to Forbes, Saptharishi and Shpilka (2014) and to Forbes' thesis. Read: SNIPPET (the statement).
For the same matrix with an indeterminate `X` in place of `alpha`, `det(WM)` is a nonzero
polynomial of degree at most `r(n - r)` after powers of `X` are removed.

**C3. M. A. Forbes, V. Guruswami, "Dimension expanders via rank condensers", RANDOM 2015;
arXiv:1411.7455.** Read: ABSTRACT and SNIPPET. Lossless seeded rank condensers and subspace
designs are the same objects.

**C4. Z. Guo, R. Raj, C. Shangguan, Z. Zhang, "Explicit rank extractors and subspace designs via
function fields, with applications to strong blocking sets", arXiv:2604.13431.** Read: SNIPPET
(definitions and history). Weak and strong lossless rank condensers and extractors.

- Relation. The matrix of C1 is `O_r(Z, s)` for `Z = diag(1, g, ..., g^(n-1))`, which is
  nonderogatory exactly when `g` has order at least `n`, with the seed on the curve
  `s = (1, alpha, ..., alpha^(n-1))`. The matrix of Gabizon and Raz is `O_r(Z, s)` for
  `Z = diag(1, alpha, ..., alpha^(n-1))` and `s = (1, ..., 1)`. So these condensers are diagonal
  cases with one random element. Theorem 5 (i) uses `n` random elements, holds for every
  nonderogatory `Z` over every field, and has a fraction `k/|S|` of bad seeds; Theorem 7 lowers
  the fraction below `1/(q-1)` when the characteristic polynomial has no small factor.

## D. Krylov sequences: minimal polynomial and block projections

**D1. G. Harrison, J. Johnson, B. D. Saunders, "Probabilistic analysis of Wiedemann's algorithm
for minimal polynomial computation", J. Symbolic Comput., doi:10.1016/j.jsc.2015.06.005;
arXiv:1412.5071.** Read: PART (definitions and the outline of the results; not the formulas).
Exact probability that a two-sided block projection keeps the minimal polynomial, in terms of the
elementary divisors, and its minimum over all matrices of a given size. Relation: an exact,
two-sided and block form of the readout law (Proposition 2).

**D2. E. Kaltofen, "Analysis of Coppersmith's block Wiedemann algorithm for the parallel solution
of sparse linear systems", Math. Comp. 64 (1995) 777-806. G. Villard, "Further analysis of
Coppersmith's block Wiedemann algorithm for the solution of sparse linear systems", ISSAC 1997.**
Read: ABSTRACT. Block projections over large fields (Kaltofen) and small fields (Villard).

**D3. W. Eberly, "Reliable Krylov-based algorithms for matrix null space and rank", ISSAC 2004.**
Read: ABSTRACT and opening page of the report. A rank algorithm that measures a Krylov space fails
when the matrix has more than one nontrivial invariant factor. Relation: Theorem 5 (ii).

## E. Subspace profiles and anti-invariant subspaces (context for Proposition 10)

**E1. S. Ram, "Subspace profiles over finite fields and q-Whittaker expansions of symmetric
functions", Forum Math. Sigma 14 (2026) e48; arXiv:2309.16607.** Read: PART (definitions, Theorem
7.1, Definition 6.3). The profile of `W` under `Delta` records the dimensions of
`W + Delta W + ... + Delta^(j-1) W`. Theorem 7.1 gives the probability that `k` uniform vectors
generate the whole space with powers of `Delta` below a given order.

**E2. A. Prasad, S. Ram, "Enumeration of anti-invariant subspaces and Touchard's formula for the
entries of the q-Hermite Catalan matrix", arXiv:2304.13947.** Read: ABSTRACT.

**E3. F. Knuppel, K. Nielsen, "k-fold anti-invariant subspaces of a linear mapping", Linear
Algebra Appl. 375 (2003) 13-19. E. A. Bender, R. Coley, D. P. Robbins, H. Rumsey Jr., "Enumeration
of subspaces by dimension sequence", J. Combin. Theory Ser. A 59 (1992) 1-11.** Read: LIST.

- Relation. In Proposition 10 the exponent `D_m(U)` is a partial sum of the profile of `U`, and
  `D_m(U) = m dim U` exactly when `U` is `(m-1)`-fold anti-invariant. Proposition 10 sums over the
  subspaces of one subspace, for one random vector; E1 sums over all subspaces, for `k` random
  vectors.

## F. Continued fractions and cyclic matrices

**F1. C. Friesen, D. Hensley, "The statistics of continued fractions for polynomials over a finite
field", Proc. Amer. Math. Soc. 124 (1996) 2661-2673.** Read: ABSTRACT. Named by the review as
context for the Hankel benchmark (Proposition 9).

**F2. H. Niederreiter, "Rational functions with partial quotients of small degree in their
continued fraction expansion", Monatsh. Math. 103 (1987) 269-288.** Read: LIST. Its statement is
used as quoted by Meidl and Ozbudak (2009).

**F3. P. M. Neumann, C. E. Praeger, "Cyclic matrices over finite fields" (1995)**, as quoted in
S. Brown, M. Giudici, S. P. Glasby, C. E. Praeger, arXiv:1405.6609. Read: SNIPPET. The proportion
of `d x d` matrices over `F_q` that are not cyclic lies between `q^-3/(1 + q^-1)` and
`q^-3/((1 - q^-1)(1 - q^-2))` for `d >= 2`.

## Searches that found no general statement

Queries of 3 December 2026 on: generic rank profile with a multiplication matrix modulo a
polynomial; f-circulant preconditioners over finite fields; minors of a Krylov matrix of a
nonderogatory matrix being linearly independent. Places read where such a statement could have
appeared: A1, B3, B4. None states Theorem 4 for a general nonderogatory matrix, and none states the
counting bounds of Theorems 7 and 8.

## What changed in version 3 because of this search

1. Theorem 4 (independent minors) is marked "extension": it has two published special cases
   (B2 and, in a one-sided form, A1) and a published analogue (B1).
2. Theorem 5 (i) is placed in the vocabulary of rank condensers (C).
3. Theorem 6 is marked as an extension of B2, as before.
4. Theorems 7 and 8 keep the mark "not located", with the remark that they are union bounds and
   that they are of no use over `F_2` and `F_3`, where B3 points to Wiedemann's sparse matrices.
5. Proposition 2 cites D1, and Proposition 10 cites E.
6. The first search missed A1 and B1. A search cannot establish absence.

## Third round: whole-text readings for version 4

Version 4 adds Corollaries 14 and 15 and Theorem 16. The sources they refer to were read again, this
time as whole texts: every part of the text was passed through the reading tool, with a list of
every numbered result requested, and then with targeted questions. This is still not a
line-by-line reading by a person, and the shell of the working environment could not download the
papers themselves.

**Pan and Zhao, arXiv:1501.05385.** Read: the whole body (characters 0 to 100,000 of 104,360; the
rest is the end of the reference list), two passes.

- The unit f-circulant has ones on the subdiagonal and `f` in the top-right corner; the general one
  is `Z_f(v) = sum v_i Z_f^i`, with first column `v`. `Z_0(v)` is lower triangular Toeplitz and
  `Z_1(v)` is circulant. This is `h(C_g)` for `g = t^n - f`, as version 3 said.
- The proof of Theorem 7.1 (Lemmas 7.1 to 7.4) expands the leading minor by multilinearity and uses
  a triangular order on index tuples. It is an extreme-term argument of the same kind as the proof
  of Kaltofen and Saunders. The conclusion is stated for a nonsingular input.
- Multiplying by an f-circulant matrix costs two discrete Fourier transforms, one inverse
  transform and `O(n)` further operations. The paper remarks that symbolic elimination needs only
  safety, not numerical safety.
- Relation to Corollary 14: over a finite field the factorization of `t^n - f` decides whether the
  counting bounds of Theorem 8 apply. Pan and Zhao take `f` complex and do not treat this.

**Forbes and Shpilka, arXiv:1111.0663.** Read: characters 0 to 200,000 of 205,849 (the rest is
references), three passes.

- Proof of Theorem 4.1: the Cauchy-Binet formula; each minor of the matrix is `alpha` to the sum
  of the chosen indices times a Vandermonde determinant; the degree is at most `nr - C(r+1,2)`;
  Lemma 4.2, an exchange lemma, shows that exactly one independent set has the largest weight, so
  the top term does not cancel.
- No random choice of `alpha` and no probability is stated; a good `alpha` is found by counting.
  No family other than the two Vandermonde-type families is considered.
- Low-rank recovery (Theorem 7.19, Corollaries 7.22, 7.25, 7.26): deterministic, `2(n+m-2r)r`
  measurements, recovery diagonal by diagonal by Prony's method. It does not use the identity
  `(AR)(LAR)^-1(LA)`.
- Relation to Theorem 16: the proof of Theorem 16 follows this one, with the least set in place
  of the largest and the weights of the first proof of Theorem 4 in place of the exact formula.

**Cheung, Kwok and Lau, "Fast matrix rank algorithms and applications", J. ACM 60 (2013),
doi:10.1145/2528404; arXiv:1203.6705.** Read: the whole text.

- The matrix is compressed to `O(k) x O(k)` by sparse random combinations along a "magical graph".
  Lemma 2.3: the compressed rank is `min{rank A, k}` with probability at least `1 - eps - k/|F|`,
  by the Schwartz-Zippel lemma. Lemma 2.1 extends the field to about `n^4` elements.
- The compressed rank never exceeds the true one. Repetition is not used to amplify.
- The introduction describes the route of Kaltofen and Saunders: `B = T1 A T2` with Toeplitz
  preconditioners, whose leading `r x r` minor is nonzero with high probability.
- Section 4.1 factors `A` as `A_{:,T} (A_{S,T})^-1 A_{S,:}`.
- Relation to Corollary 15: same route and same shape of factorization. Corollary 15 changes the
  guarantee, not the running time: a field of four or more elements, with repetition.

**Chen and others (2002).** Read: the whole text, a second pass.

- `PRECONDRXR`: "the r x r leading principal minor is nonzero, where r is the rank".
  `PRECONDGEN`: all leading principal minors up to the rank.
- The paper says that proofs by the Schwartz-Zippel lemma need a field extension of logarithmic
  degree, and that efficient `PRECONDGEN` is open over small fields. Theorem 8 does not settle
  this: its bound for all the minors needs `q > 2r + 1`.
- Over small fields, Wiedemann's sparse matrices give `PRECONDRXR` with a probability bounded
  below by a constant, with about `n (log n)^2` nonzero entries.
- It does not discuss preconditioners with very few random elements.

**Heyman and Shparlinski, "Counting irreducible binomials over finite fields", arXiv:1504.01172.**
Read: Lemma 6 only. `x^t - a` is irreducible over `F_q` exactly when `rad(t)` divides the order of
`a`, `gcd(t, (q-1)/ord(a)) = 1`, and `q = 1 mod 4` if `4 | t`. Attributed there to Lidl and
Niederreiter, *Finite Fields* (1983), Theorem 3.75. The book was not read. The third test file
checks the criterion against a direct test in 1,650 cases.

**Search for a preconditioner with one random element for a general modulus.** Nothing was found
beyond the diagonal case of Gabizon and Raz and of Forbes and Shpilka. Status of Theorem 16 for
other matrices: not located.

## Fourth round: readings for version 5

Version 5 answers a second independent review, which was written against version 4. The review named
four bodies of work that version 4 did not cite: the Wozencraft ensemble of codes, hashing with a
linear feedback shift register, the Lanczos method with random vectors, and the skeleton
decomposition. It also asked for the worst case of the triangular Toeplitz matrices (the modulus
`t^n`). Each source below was read through the tool that answers targeted questions about a
document. The tool returns answers, not the text, and the shell could not download the papers. So
these are PART readings unless marked otherwise, and the caution of the first page applies.

**Shpilka, "New constructions of WOM codes using the Wozencraft ensemble", arXiv:1110.6590.**
PART: Section 4.1.

- The ensemble is the set of maps `x -> (x, a x)`, with `a` in a field of `2^n` elements. Lemma 4.1
  and Corollary 4.2 count the multipliers `a` for which the image meets a given set; Lemma 4.3 and
  Corollary 4.4 give the form used later in the paper. The count is the one in the proof of
  Theorem 7: a nonzero pair lies in the graph of at most one multiplication.
- The paper attributes the ensemble to Wozencraft and cites Massey (1963) and Justesen (1972).
- Relation: for an irreducible modulus the one-sided bound of Theorem 7 (iii) is this counting
  argument, and Theorem 8 applies it on each side. Version 5 says so in the status table, in
  Remarks 4 and 5 and in the related work. The two-sided statement was not found there.

**Massey, *Threshold Decoding*, MIT Research Laboratory of Electronics, Technical Report 410
(1963); Justesen, IEEE Trans. Inform. Theory 18 (1972), 652-656.** LIST: taken from the reference
list of the paper above. Not read. Version 5 cites them at second hand and says so.

**Krawczyk, "LFSR-based hashing and authentication", CRYPTO '94, LNCS 839, 129-139.** PART:
Section 3.2 and Theorems 8 and 9, from a scanned copy.

- The construction is over `GF(2)`. The key is an irreducible polynomial `p` of degree `n` and a
  nonzero initial state `s`. Row `i` of the hashing matrix is the state of the shift register with
  connection polynomial `p` after `i` steps, so the matrix is `O_m(C_p, s)` in the notation here.
- Theorem 8 writes the hash as `B D B^-1 s`, with `D` built from the message. Theorem 9 states that
  the family is epsilon-balanced. The value of epsilon could not be read from the scan.
- Relation: Remark 9 of version 5. For a fixed irreducible `p` and a uniform state, the hash of a
  nonzero message is uniform, so two messages collide with probability exactly `q^-m`. That is
  Proposition 1 (ii), and it also follows from the form in Theorem 8. Krawczyk's own analysis is
  for a random `p`, which Remark 9 does not treat.

**Eberly and Kaltofen, "On randomized Lanczos algorithms", ISSAC '97; the version with proofs.**
PART: Lemma 3.2, Theorem 4.2, Section 8.

- Lemma 3.2: the Lanczos recurrence runs without breakdown exactly when the Hankel matrix of the
  projected sequence has generic rank profile. Theorem 4.2: with random diagonal scaling and
  random vectors over a set `S`, this holds with probability at least `1 - n(n+1)/|S|`.
- The analysis needs a field that is large compared with `n`.
- Relation: Remark 8 of version 5. With `A = I` and the transposed Krylov matrix on the right, the
  product in Theorem 6 is that Hankel matrix. Theorems 6 and 8 are stated for two independent
  seeds, so they do not cover the symmetric case with one vector.

**Eberly, "Early termination over small fields", ISSAC '03; technical report.** PART: Lemma 4.2.
It treats sequences with independent uniform projections on both sides. The symmetric case with a
single vector is not covered there either. Cited before; read again for Remark 8.

**Nakatsukasa, "Fast and stable randomized low-rank matrix approximation", arXiv:2009.11392.**
PART: the introduction and equation (3).

- Generalized Nystrom: `A` is approximated by `(A X)(Y^T A X)^+ (Y^T A)` for two sketching
  matrices. The paper credits the form to Clarkson and Woodruff (2009), and it becomes a CUR
  decomposition when the sketches select rows and columns.
- Relation: the factorization of Corollary 15 (ii) is this formula in exact arithmetic for a
  matrix of rank `r`. Version 5 says so and claims nothing about it. Items (iv) to (vi) of the
  corollary are elementary: more rows than the rank, a check that costs no product with `A`, and
  a probe.

**Forbes and Guruswami, "Dimension expanders via rank condensers", arXiv:1411.7455.** PART:
Definition 2.4. A family of maps is a weak `(r, L)`-lossless rank condenser if, for every subspace
of dimension `r`, at most `L` of the maps lose rank on it. Corollary 17 of version 5 is stated in
these terms: any `k(n-1)+1` values of `alpha` contain a good one.

**Anzis, Chen, Gao, Kim, Li and Patrias, "Jacobi-Trudi determinants over finite fields",
arXiv:1611.00216.** PART: Theorem 5.5, Proposition 5.9, Conjecture 5.10 and the worked families.

- The paper studies the probability `P` that a Schur function vanishes when the complete
  symmetric functions `h_1, h_2, ...` are independent and uniform in `F_q`. Theorem 5.5:
  `1/q <= P <= 1/q + N(N-1)/q^2` for a shape with `N` cells. Proposition 5.9 gives
  `1 - prod_{i<=k} (1 - q^-i)` for shapes with large gaps. Conjecture 5.10: `P` is at most that
  product formula for every shape with `k` parts. Hooks, rectangles and staircases give `1/q`.
- Relation: Corollary 22 of version 5. A Jacobi-Trudi determinant is a maximal minor of a
  triangular Toeplitz matrix with first entry 1, so Theorem 19 (iii) gives
  `P <= q^-1 + ... + q^-j` with `j = min(k, lambda_1)`. This is weaker than the conjecture and does
  not prove it. The fourth test file compares 93 shapes with the values of the paper.
- This paper was already cited for Proposition 9. Version 4 did not see this connection.

**Kaltofen and Lobo, "On rank properties of Toeplitz matrices over finite fields", ISSAC '96.**
PART: the introduction and Theorem 5. The preconditioner of Kaltofen and Saunders is used there
over an extension field of degree `O(log n)`, and the behaviour over small fields is left open.

**Mohapatra, "Near-quadratic time multivariate polynomial interpolation", arXiv:2610.30907.**
PART: Lemma 6.17. It restates Theorem 2 of Kaltofen and Saunders with the bound
`1 - r(r+1)/|S|`. Cited only to show that the bound of 1991 is the form still in use in 2026.

**Stanley, *Enumerative Combinatorics*, volume 2, Theorem 7.21.2.** LIST: the principal
specialization of Schur functions, as quoted in arXiv:1004.0747 and arXiv:1904.08904. The book was
not read. The Lemma of Section 11 is this formula; version 5 attributes it.

### Searches for the new statements of version 5

The searches of version 5 looked for bounds on triangular Toeplitz preconditioners over finite
fields and for the count over invertible elements that proves Theorem 19. The closest statements
found are the ones above: the bound `r(r+1)/|S|` of 1991 as it is still quoted (Mohapatra), the use
of an extension field (Kaltofen and Lobo), the count of the Wozencraft ensemble (Shpilka), and the
conjecture of Anzis and others. None states Theorem 19 or Theorem 20, so their status is "not
located". As before, a search cannot establish absence, and the first search for this paper missed
two relevant papers.

### What changed in version 5 because of this round

1. Theorem 7 (iii) and Theorem 8 carry an attribution: on each side the count is that of the
   Wozencraft ensemble.
2. Corollary 15 (ii) is named as the generalized Nystrom, or skeleton, decomposition.
3. The Lemma of Section 11 is attributed to the principal specialization.
4. Remarks 8 and 9 record the Lanczos and the shift-register readings, with what they do not cover.
5. Corollary 22 states the relation to the conjecture of Anzis and others, as a weaker bound.
6. Three further readings that the review suggested (extraction from linear sources, the rank of a
   stream, constacyclic codes) are listed in Section 9 as not pursued: no source was read for
   them.

## Fifth round: readings for version 6

Version 6 adds two applications: singular systems and null spaces over a small field (Section 13),
and Jacobi-Trudi determinants (Section 14). The request behind it was for a problem that only these
methods can solve. The reading below found no such problem, and the paper says so: for the first
application other methods exist, and for the second the result is partial. As in the fourth round,
the sources were read through the tool that answers targeted questions about a document, so they
are PART readings unless marked otherwise. Kaltofen and Saunders was read again in the text of the
paper itself.

**Kaltofen and Saunders, "On Wiedemann's method of solving sparse linear systems" (1991).** PART,
in the text: Sections 1 and 4.

- Section 1 summarizes Wiedemann's method: the field is assumed to have at least `50 n^2 log n`
  elements, otherwise one passes to an extension; in the singular case the cost is `O(n log n)`
  calls to the black box and `O(n^2 log^2 n)` field operations.
- Theorem 2: all leading minors of `U A L` up to order `r` are nonzero with probability at least
  `1 - r(r+1)/card(S)`. Lemma 2 and Theorem 3: the rank from the degree of a minimal polynomial after
  a random diagonal multiplier, with `5n - 2` random elements, `O(n)` products and
  `O(n^2 log n loglog n)` operations, correct with probability at least `1 - 3n(n+1)/(2 card(S))`.
  Lemma 3 and Theorem 4: once the leading `r x r` block is nonsingular, `y - v` samples the
  solutions uniformly; `O(r)` further products and `O(r n log n loglog n)` operations.
- Relation: Theorem 26 (b) uses the argument of their Theorem 4. The first two rows of Table 4 are
  these figures. The paragraph "When the rank is known" combines their Lemma 3 and Theorem 4 with
  Theorem 20 of the paper.

**Eberly, "Black box linear algebra: extending Wiedemann's analysis of a sparse matrix
preconditioner for computations over small fields", arXiv:1607.04514.** PART: abstract,
introduction. arXiv lists one version, of July 2016; the text returned by the tool carries the date
29 April 2018 in its title block.

- The report extends Wiedemann's analysis of a sparse preconditioner. Its abstract describes this
  as part of ongoing work to show that the preconditioner bounds the number of nontrivial nilpotent
  blocks while still allowing uniform sampling from the null space, and the introduction calls the
  report work in progress. The abstract names the number field sieve as the application and says
  that the approach would be asymptotically more efficient, by a small factor, than alternatives
  that use other preconditioners or computations over field extensions. What the report proves is
  a result on appended sparse rows and nonsingularity (its Theorems 1.1 and 1.2).
- Relation: it is the motivation quoted in Section 13. Two later reports that appeared only in
  search results (arXiv:1803.03864 and arXiv:1204.3735) were not read and are not cited.

**Eberly, "Reliable Krylov-based algorithms for matrix null space and rank", ISSAC 2004.** PART, in
its technical report version. A block Lanczos algorithm samples the null space and is proved
reliable over large fields; for small fields it is run over an extension of logarithmic degree. The
rank over a small field is found with sparse multipliers `L A R`, at a cost factor of about
`(log_q N)^2`; its Theorem 3.9 bounds the number of nilpotent blocks.

**Elsheikh, "Smith normal form over local rings and related problems", PhD thesis, University of
Waterloo, 2017.** PART: Section 3.2 and Corollary 3.1.

- Null-space sampling with diagonal multipliers over an extension field with at least `3n/eps`
  elements, at a cost of `O(r mu log(n/eps) + r^2 M(log(n/eps)))`; with Wiedemann's sparse
  multipliers, probability `1 - 1/n` at a cost of `O(r mu + r n log^2 n)`. The thesis remarks that
  over small fields few preconditioners work without an extension, which adds a logarithmic factor.
- Relation: rows three and four of Table 4. These figures are as returned by the reading and were
  not rederived.

**Turner, "Black box linear algebra with the LinBox library", PhD thesis, 2002.** PART: the account
of singular systems (a solution is read off when the preconditioned matrix has no nilpotent block
of size above 1) and the lists of preconditioner problems.

**Giesbrecht, "Computing Smith forms modulo p^2 of sparse matrices faster than matrix
multiplication", arXiv:2607.05800.** PART: Lemma 5.1, which states the conditioning to a nonsingular
leading block after Kaltofen and Saunders, with an extension of degree `O(log n + log(1/eps))` over
a small field.

**Anzis, Chen, Gao, Kim, Li and Patrias, arXiv:1611.00216.** PART, read again: Corollary 3.3,
Proposition 3.4, Definition 4.6, Lemma 5.4, Theorem 5.5 with its proof, Proposition 5.9,
Conjecture 5.10.

- Corollary 3.3: a shape and its transpose have the same probability. Proposition 3.4: for hooks of
  pairwise distinct sizes the events are independent. Definition 4.6: the map `psi` uses each
  nonzero constant entry of the Jacobi-Trudi matrix as a pivot and deletes its row and column.
  Theorem 5.5 states `P = 1/q + O(1/q^2)`; its proof contains the explicit bound
  `1/q + n(n-1)/q^2`, where `n` is the size of `psi(M)`. Proposition 5.9: if
  `lambda_i - lambda_(i+1) >= k - 1` for all `i`, the probability is that of a uniform `k x k`
  matrix when `lambda_k >= k`, and of a uniform `(k-1) x (k-1)` matrix otherwise. Conjecture 5.10:
  `P <= 1 - prod_{i<=k} (1 - q^-i)` for every shape with `k` parts.
- Correction: the note of the fourth round gave Theorem 5.5 as a bound with `N` the number of
  cells. That was wrong. The theorem is asymptotic, the explicit bound is inside its proof, and its
  parameter is the size of the reduced matrix. Version 6 corrects the status table of the paper.
- Relation: the rows deleted by `psi` are those with `lambda_i < i`, so the reduced matrix has size
  `D`, the side of the Durfee square. This is our observation; the paper does not state it.
  Proposition 27 has `q^-2 + ... + q^-D` where their proof has `D(D-1)/q^2`. Proposition 28
  contains both cases of their Proposition 5.9, and its triangular argument is that of their
  Proposition 3.4.

**Dwivedi, Blasiak and Grinberg, "Multislant matrices and Jacobi-Trudi determinants over finite
fields", arXiv:2302.07239; Finite Fields Appl., doi:10.1016/j.ffa.2023.102262.** PART. Exact
formulas for the probability for a family of staircase shapes, which confirm Conjecture 5.10 for
that family; no upper bound for general shapes was found in it; it states a further conjecture
(its Conjecture 3.3).

**Dwivedi and Grinberg, "On the rank of Hankel matrices over finite fields", arXiv:2109.05415;
Linear Algebra Appl., doi:10.1016/j.laa.2022.02.014.** ABSTRACT. It reproves one evaluation of
Anzis and others through the ranks of Hankel matrices.

### Searches for the statements of version 6

The searches looked for preconditioners that remove nilpotent blocks over small fields, for
multiplication in an extension field used as a preconditioner, and for upper bounds on the
probability that a Jacobi-Trudi determinant vanishes. The closest statements found are the ones
above. None states Corollary 24, Theorem 26 or Proposition 27, so their status is "not located".
The count behind Theorem 23 is that of the Wozencraft ensemble, and the step from it to Corollary 24
is short; a reader in black-box linear algebra may know it. As before, a search cannot establish
absence.

### What changed in version 6 because of this round

1. Table 4 sets Theorem 26 beside four published methods for the same problem, and the introduction
   says that neither application is a problem that only these methods solve.
2. Theorem 26 (b) credits the sampling argument to Kaltofen and Saunders, Theorem 4.
3. The bound of Anzis and others is corrected in the status table: its parameter is the size of a
   reduced matrix.
4. Proposition 28 is stated with its sources: Proposition 3.4 for the argument, and Proposition 5.9
   as a special case.
5. Computations (not proofs): Conjecture 5.10 holds on every shape enumerated. The form with the
   Durfee square in place of the number of parts fails; the smallest case, in the order of
   `lambda_1 + k - 1`, is `(6,3,3,2,1)` with its conjugate, over `F_2` and over `F_3`.

## Sixth round: readings for version 7

Version 7 adds Section 15, on a fixed seed read through a sliding window. The request behind it was
to add an effective solution of the Skolem problem as an assumption and to see what follows. A
formal statement of such a solution in Lean 4, with its proof omitted, had been supplied to the
author together with other statements. It appears in the paper as Hypothesis S, and only parts (a)
and (b) of Corollary 32 use it. The readings below were made to state correctly what is known
without that hypothesis. They are PART readings through the tool that answers targeted questions
about a document, unless marked otherwise.

**Evertse, Schlickewei and Schmidt, "Linear equations in variables which lie in a multiplicative
group", Ann. of Math. 155 (2002); arXiv:math/0409604.** PART: the abstract, and in Section 1 the
definitions and Theorem 1.2. The text read is the arXiv version; the journal reference in the
bibliography is given from memory and was not on the pages read.

- Setting: `K` an algebraically closed field of characteristic 0. A linear recurrence sequence is
  simple if its companion polynomial has only simple zeros, and nondegenerate if no quotient of two
  of its roots is a root of unity.
- Theorem 1.2, for a simple sequence of order `n >= 3`: the set of its zeros is the union of at
  most `exp((6n)^(3n))` single integers and arithmetic progressions; for a nondegenerate sequence
  it has at most that many elements.
- The paper quotes the theorem of Skolem, Mahler and Lech for arbitrary sequences, and bounds of
  Schmidt for sequences that are not simple, which are triply exponential in the order (Acta Math.
  1999 and Publ. Math. Debrecen 2000; LIST).
- Use: Proposition 31 (ii). The sequence of window determinants is simple when `Z` has distinct
  eigenvalues, with order at most `binomial(n, k)`.

**Bacik, "Completing the picture for the Skolem Problem on order-4 linear recurrence sequences",
TheoretiCS 4 (2025), article 28, doi:10.46298/theoretics.25.28; arXiv:2409.01221.** PART: the
abstract and the introduction.

- The Skolem Problem: to decide whether a given linear recurrence sequence has a zero.
- The theorem of Skolem, Mahler and Lech, as stated there: over an integral domain of
  characteristic zero the zero set is a finite set together with finitely many arithmetic
  progressions. All known proofs are ineffective.
- Decidability: for algebraic sequences of order at most 3 and real algebraic sequences of order at
  most 4 (Tijdeman, Mignotte and Shorey 1984; Vereshchagin 1985; LIST). This paper proves it for
  all algebraic sequences of order at most 4. It is not known for integer sequences of order 5.
- Also mentioned there: decidability for reversible integer sequences of order at most 7 (Lipton
  and others, LICS 2022; LIST), and for simple rational sequences under the p-adic Schanuel
  conjecture and the Skolem conjecture (Bilu and others, MFCS 2022; LIST).
- Use: Proposition 31 (i), the paragraph before Hypothesis S, and the related-work paragraph.

**Chonev, Ouaknine and Worrell, "On the complexity of the Orbit Problem", J. ACM (2016),
doi:10.1145/2857050; arXiv:1303.2981.** PART: the abstract and the introduction.

- The Orbit Problem of Kannan and Lipton asks whether `A^n x = y` for some `n`; the
  higher-dimensional version asks whether `A^n x` lies in a given subspace `V`.
- The Skolem Problem, whether `y^T A^n x = 0` for some `n`, is the case in which `V` has dimension
  `m - 1` for matrices of size `m`.
- Results: polynomial time when `V` has dimension 1, and membership in `NP^RP` for dimension 2 or 3.
- The arithmetic progressions in the zero set of a sequence can be computed (Berstel and Mignotte;
  LIST); what is hard is the finite part.
- Use: the remark after Corollary 32. For `k = 1` a window fails on the line spanned by `x` at shift
  `m` exactly when `Z^m x` lies in the kernel of the seed, so part (c) of the corollary is this known
  relation.

**Bacik and Varonka, "On the Subspace Orbit Problem and the Simultaneous Skolem Problem",
arXiv:2601.18349 (to appear at LICS 2026).** ABSTRACT. The case of a hyperplane is equivalent to
the Skolem Problem; decidability is open for target subspaces of dimension 4; the paper proves
decidability when the dimension of the target is logarithmic in that of the orbit.

**Not from the literature: the supplied statement.** A Lean 4 file that states an effective
solution of the Skolem problem for integer sequences: a computable bound for the first zero in
terms of the order and of the size of the coefficients and initial values, and eventual periodicity
of the zeros beyond that bound with an explicit period. The file ends in `sorry`: it contains no
proof, and no proof was seen. It was supplied together with forty other files of statements, most
of them on Diophantine equations and on L-functions of number fields, which are not used. The file is not distributed
with the paper, and its bound and period are not reproduced; the paper says only that they are
far beyond computation.

### Searches for the statements of version 7

Two searches were made: for the relation between the Orbit Problem and the Skolem problem, and for
recurrences satisfied by Hankel determinants of a linear recurrence sequence. The first found the
papers above. The second found nothing that states Proposition 29 for Krylov windows; the fact
that minors of the powers of a matrix satisfy the recurrence of a compound matrix is classical, and
Proposition 29 is marked elementary and "not searched for separately". Seen only in search results
and not read: Everett, "Deciding subspace reachability problems with application to Skolem's
Problem", arXiv:2410.06528 (SNIPPET).

### What changed in version 7 because of this round

1. Section 15 separates what is unconditional (Propositions 29 to 31) from what is conditional
   (Corollary 32 (a) and (b)), and states the hypothesis in mathematical terms.
2. Proposition 31 (ii) uses the bound of Evertse, Schlickewei and Schmidt, so the number of failing
   windows is bounded without any hypothesis; the hypothesis adds where they are.
3. The paragraph after Corollary 32 credits part (c) to the known relation between the Skolem
   problem and the Orbit Problem.
4. The section ends by saying that no application was found that the hypothesis makes possible, and
   why.

## Seventh round: readings for version 8

Version 8 adds Section 16. The request behind it was to expand Theorems 23 to 26 and to put the
application of Section 13 in a form that can be tested without leaning on the literature. So this
round is short by design: the new propositions are elementary, the benchmark defines the
multipliers it measures, and no figure of Section 16 is taken from a source. Two things were looked
up: the name of the extremal pair of subspaces of Proposition 34 (ii), and what is known about
certificates for a system without a solution. The second search turned up a paper that the earlier
versions should have cited.

**Lavrauw, "Scattered spaces in Galois geometry", arXiv:1512.05251v2 (27 January 2016).** PART,
through the tool that answers targeted questions about a document: the definitions of Section 2,
Theorems 3.4 and 3.6, Example 3.2, the opening of Section 4.3 and Theorem 4.23. The page read is
the arXiv version and names no journal; the book reference in the bibliography ("Contemporary
Developments in Finite Fields and Applications", World Scientific, 2016, pages 195 to 216) is taken
from a search result and was not seen on the pages read.

- Definition (Section 2): a subspace is scattered with respect to a set of subspaces if it meets
  each of them in at most a one-dimensional subspace.
- Desarguesian spread (Section 2): the spread obtained by field reduction, whose members are the
  sets `{lambda v}` with `lambda` in the larger field.
- Theorem 3.6, attributed there to Blokhuis and Lavrauw: a scattered subspace with respect to the
  Desarguesian spread of `F_q^(rt)` coming from `F_(q^t)^r` has dimension at most `rt/2`. For any
  spread the bound is `rt - t` (Theorem 3.4, same attribution).
- Example 3.2: over `F_2` with `t = 6`, the subspace of the pairs `(x, x^2)` is given as maximum
  scattered; the example is computed with a software package and is not attributed to a theorem.
- Section 4.3: a scattered linear set of rank `k` has `(q^k - 1)/(q - 1)` points, the largest number
  possible.
- Theorem 4.23, attributed to Sheekey: scattered subspaces with respect to the spread for `r = 2`
  as graphs of linearized polynomials, and the link with rank-metric codes.
- Use: Remark 14 and the paragraph "Scattered subspaces" of Section 1.5. In our notation `r = 2`,
  `t = n/2`, the members of the spread are the sets `hL`, and `N_theta` is the graph of `x -> x^q`
  in the coordinates `1, theta`. Proposition 34 (ii) has its own proof, of five lines; the survey
  supplies the names, the bound `n/2`, and the remark that the count is the number of points of a
  scattered linear set.
- Not in the pages read: the example `{(x, x^q)}` for general `q` as a stated result. The paper
  says only that the example is of a standard kind and cites Example 3.2 for `q = 2`.

**Blokhuis and Lavrauw, "Scattered spaces with respect to a spread in PG(n, q)", Geom. Dedicata 81
(2000), 231-243.** LIST: cited from the survey above for the bound `rt/2`. Not read.

**Mulders, "Certified sparse linear system solving", J. Symbolic Comput. (2004),
doi:10.1016/j.jsc.2004.03.008; report version: Technical Report 357, Department of Computer
Science, ETH Zurich, December 2000.** ABSTRACT, in two versions. The page of the report in the
ETH research collection gives its abstract; a search result gives the first two sentences of the
abstract of the journal version. The journal's page could not be opened, and no copy of the text
was found. The volume and pages of the journal version were not seen and are not given.

- Report abstract: Wiedemann's algorithm solves sparse systems over finite fields; systems without
  the properties it needs are preconditioned; Kaltofen and Saunders (1991) give another
  preconditioning; Giesbrecht, Lobo and Saunders (1998) use these techniques for sparse Diophantine
  systems over the integers, with certification of inconsistency; all of these need a coefficient
  field or ring of sufficient size, or else an extension; Mulders and Storjohann (2000) developed an
  extended Diophantine solver for dense systems; this report does the same for sparse systems, with
  algorithms that work for fields and rings of any size, so that no extensions are needed.
- Journal abstract, opening: a Las Vegas randomized algorithm for sparse linear systems over
  principal ideal domains; it works for domains of any size without ring extensions.
- Not seen: the method (which preconditioner, over which field), the cost in products by the
  matrix, the probability of success of one attempt, and how inconsistency is certified.
- Bearing on the paper. This is a solver for sparse systems over small fields, with certified
  answers and without a field extension, published in 2004. Versions 6 and 7 said that the proved
  methods found for small fields extend the field or use sparse multipliers, and did not cite it.
  Whether it is one of those two kinds, or a third, cannot be said from the abstract. Version 8
  therefore names it in Sections 1.3, 1.5, 13 and 16, says that it was not read, leaves it out of
  Table 4, and warns that "not located" for Corollary 24 and Theorem 26 must be read with this in
  mind. It is the first item on the list of texts that a reader of this work should obtain.

**Giesbrecht, Lobo and Saunders, "Certifying inconsistency of sparse linear systems",
doi:10.1145/271130.271194.** SNIPPET and LIST: the title and the identifier from a search result,
and the description in the abstract of Mulders's report, which cites it as a paper of 1998. Not
read; the venue is not given in the bibliography because it was not seen.

- Use: the paragraph after Proposition 36, which says that certificates of inconsistency for sparse
  systems are in the literature. Proposition 36 (i) claims only the exact probability `1/q` for a
  uniform left null vector, and that the sampler of Theorem 26 (b) supplies one.

**Seen only in search results and not used:** Mulders and Storjohann, "Certified dense linear
system solving", J. Symbolic Comput. (2004), whose abstract describes a randomized algorithm over
a principal ideal domain that returns a solution of minimal denominator with a certificate; and
their "Diophantine linear system solving" (ISSAC 1999), in which a random matrix with entries 0
and 1 is effective with probability at least 1/4. Both concern dense systems.

### Searches for the statements of version 8

Three searches: for the name and the largest dimension of scattered subspaces; for certificates of
inconsistency of sparse systems; and for the text of Mulders's paper. Propositions 33 to 36 were
not searched for beyond this. Proposition 33 uses the Fitting decomposition of the preconditioned
matrix, which a reader in black-box linear algebra will know from the treatment of singular
systems; Proposition 35 is the remark that a family of multipliers with a common invariant subspace
cannot move a subspace off it. Neither is claimed as new.

### What changed in version 8 because of this round

1. Mulders (2004) and Giesbrecht, Lobo and Saunders are cited, with a plain statement that they
   were not read, in the introduction, in the related work, in Section 13 and after Proposition 36.
2. The comparison with other methods in Section 13 (Table 4) is no longer the basis of the claim.
   Section 16 says so, and replaces it by predictions and measurements that do not use the
   literature; its last subsection says that the benchmark measures multipliers defined in the
   paper and says nothing about the published algorithms.
3. Remark 14 gives the extremal pair of Proposition 34 (ii) its name from finite geometry.

### Texts that could not be obtained in this round

1. T. Mulders, "Certified sparse linear system solving", J. Symbolic Comput. (2004),
   doi:10.1016/j.jsc.2004.03.008, or the ETH technical report 357 (2000) of the same title.
2. M. Giesbrecht, A. Lobo, B. D. Saunders, "Certifying inconsistency of sparse linear systems"
   (ISSAC 1998, by the citation in Mulders's report).
3. A. Blokhuis, M. Lavrauw, "Scattered spaces with respect to a spread in PG(n, q)", Geom.
   Dedicata 81 (2000), 231-243.

## Eighth round: readings for version 9

Two items were supplied to the author after version 8: the report version of Mulders's paper, and
the source archive of the SpaSM library. Both change how Section 13 has to be read, so version 9
rewrites the passages that concern them.

**Mulders, "Certified sparse linear system solving", Technical Report 357, Department of Computer
Science, ETH Zurich, December 2000 (34 pages).** FULL. The journal version (J. Symbolic Comput.,
2004) was still not seen, and may differ; every statement below is from the report.

- Section 2. A square matrix is *good* if `X^2` does not divide its minimal polynomial. For a good
  `A`: `b` is in the column space exactly when `X` does not divide the minimal polynomial of `b`
  (Lemma 2.1), so Wiedemann's formula solves every consistent system. Lemma 2.2 gives seven
  equivalent conditions, among them `C(A) ∩ N_R(A) = 0`. The report says that Lemmas 2.1 and 2.2
  were first communicated to the author by G. Villard, and that Villard's results appear in Chen,
  Eberly, Kaltofen, Saunders, Turner and Villard (2000).
- `P` is a *good preconditioner* for `A` if `C(PA) + N_R(A)` is the whole space; equivalently
  `R(AP) + N_L(A)` is (Lemma 2.4). Then `PA` and `AP` are good and `x(PA, Pb) = P x(AP, b)` solves
  `Ax = b` (Lemmas 2.3, 2.5). The rank is not needed.
- Section 3. A random `λ`-sparse row matrix has row `i` of density
  `w_i = min(1 - 1/#U, λ log(m)/(m - i + 1))`, entries from a finite set `U` containing 0. The
  preconditioner is `P = Q Q^` (a sparse column matrix times a sparse row matrix); it is good with
  probability at least `p(r, k, λ, 1/#U)^2`, `p(a,b,c,d) = (1 - a/b^c)(1 - d - d^2)` (Lemma 3.5,
  Corollary 3.1), for a field of any size. Expected nonzero entries at most
  `λ (n+m) log(k) (1 + log(k))`; one product costs `O(λ (n+m) log(k)^2)` operations plus one
  product by `A` (Lemma 3.9). Three variants: `PAQ`, `QPA`, `AQP`. The solution returned must be
  tested; two examples show wrong outputs otherwise.
- Section 4. Sampling the kernel "in some sense": a vector outside any given proper subspace with
  probability at least `(1 - 1/#U) p^2` (Corollary 4.1). Certificate of inconsistency: Lemma 4.5
  ("well-known", with a reference to Giesbrecht, Lobo and Saunders), and Corollary 4.2.
- Sections 5 to 7. Systems over a principal ideal domain: a solution with minimal denominator and
  a certificate of minimality, after an expected constant number of rational solves (Lemma 7.4).
  In the proof of Lemma 7.2 the probability of a good preconditioner for `U = {0,1}` is bounded
  below by 1/32. Not used in this paper.
- Section 8. Black boxes for `A` and for its transpose are needed.

Bearing on the paper, stated plainly.

1. The reduction of Section 13 (a one-sided multiplier after which the product has no nilpotent
   block of size above 1, so that Wiedemann's method works without the rank and over a small
   field) is in this report, with the basic lemmas credited to Villard. Versions 6 to 8 reached it
   independently and presented it without attribution. Version 9 attributes it, in the abstract,
   in Sections 1.3, 1.5 and 13, and in the notes after the references.
2. What remains ours in Section 13: the multiplier `M_h`; the exact count of Theorem 23 with the
   bound `1/(q-1)`; Proposition 25; the exactly uniform sampler; and Section 16. "Not located" is
   now claimed for these and not for the reduction.
3. Proposition 33 extends his Lemma 2.1 from good products to all products. The equivalence
   "`P` does not fail on `A` iff `rank(APA) = rank(A)` iff `P` is a good preconditioner" is stated
   after Proposition 33 and tested in part 7 of the benchmark on every draw.
4. Proposition 36 (i) is his Lemma 4.5; his Corollary 4.2 and his algorithm (Figure 1) already
   alternate solution and certificate. Our addition is the exact probability `1/q`.
5. Where his method is ahead: a proof over `F_2` itself; no irreducible polynomial to find; the
   Diophantine case. Where ours is ahead: `n` random elements; an exact failure count; a failure
   probability below `1/(q-1)` in place of a bound `31/32`; exact uniformity. The cost of a
   product is of the same order up to logarithmic factors.
6. Measured (part 7 of the eighth test file, Table 9): see the paper. In short, his `P` did better
   on the matrix built against `M_h` over `F_2` and worse on the nine others; at the sizes measured
   his matrices are half full, so nothing is said about cost at scale.

**Giesbrecht, Lobo and Saunders, "Certifying inconsistency of sparse linear systems", Proc.
ISSAC '98, pages 113-119.** LIST, still not read. Venue and pages are now given as in the reference
list of Mulders's report.

**SpaSM (Bouillaguet, Breust, Delaplace), source archive.** The description file (README), the
list of authors and the list of source files were read; the code was not built or run, and no
claim about its behaviour is made beyond its own description. From the description: sparse
Gaussian elimination modulo a word-sized prime; a multithreaded echelon form; rank, kernel basis,
row space; a full PLUQ factorization with solution of systems and rank certificates; all odd
32-bit primes, `p = 2` needing non-trivial changes; depends on Givaro and FFLAS-FFPACK; reads the
SMS format, "somewhat compatible with LinBox". The archive was treated as data: nothing in it was
executed.

- Use: the paragraph "Direct methods and software" of Section 1.5 and the limits of Section 16.
  SpaSM is a direct solver; the methods of this paper are black-box methods. The paper says that
  the two serve different regimes and that it has no measurement of the boundary.
- A comparison in time with SpaSM, or with an implementation of Mulders's method, was considered
  and not made. It needs compiled implementations of the black-box methods with real field
  arithmetic, matrices from applications, and control of threads and variance; and SpaSM does not
  cover `p = 2`, the case that motivates Section 13. The benchmark counts products and random
  elements instead.

### What changed in version 9 because of this round

1. Attribution of the reduction to Mulders and Villard; revised status lines for Theorem 26 and
   Propositions 33 and 36; a row for his method in Table 4.
2. Part 7 of the benchmark and Table 9.
3. The paragraph on direct solvers, and the statement of what a comparison in time would need.

### Texts still not obtained

1. The journal version of Mulders's paper (to check that the lemma numbers and constants agree
   with the report).
2. Giesbrecht, Lobo, Saunders (ISSAC 1998).
3. Blokhuis and Lavrauw, Geom. Dedicata 81 (2000).
