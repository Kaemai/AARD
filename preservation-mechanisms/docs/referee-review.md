# Referee review: literature and weak points

11 December 2026

> **Repository copy.** This is the *Referee review* tab of the project's working document, revision 13, exported on 15 December 2026. In the text a "tab" is one of the six files of this folder: [Report](report.md), [Proofs](proofs.md), [Theorem index](theorem-index.md), [General theorems](general-theorems.md), [Referee review](referee-review.md), [Recent work and avenues](recent-work.md). The Lean project that the text calls `aard_lean_project.zip` is the folder [`lean/`](../lean/); the test scripts E1 to E75 and their log belong to the folder `tests/`, and the top-level [README](../README.md) says what is in the repository. Display formulas are LaTeX, which GitHub renders; [pdf/referee-review.pdf](pdf/referee-review.pdf) is a paginated copy, in which they appear as LaTeX source.

This review describes the Report as it stood before the revision of 11 December 2026. The section State of the fixes says what was done about each of the sixteen weak points, and what is left.

The mathematics of the report survives the checks made here; its claims of novelty and of unification do not survive as they stand. The search found published work that contains or anticipates fifteen of its results, most of them labelled original consequences. The general form of R54 is a lemma of 2014, and the non-vanishing in R38 a theorem of 1990.

A referee would raise four further objections that no citation repairs. An open problem is used as a theorem (Hypothesis S). The theorems are stated against a source that readers cannot see. The Lean proofs cover lemmas and not the theorems. The tests were written by the author of the proofs.

Four checks made for this review support the mathematics itself. The stacking law R26 reproduces two published formulas as exact fractions. The two stronger published forms of R54 hold on 32,826 subspaces. The sums of R43 behave as coefficients of an L-function to eleven digits.

## Prior work by theme

### Random Krylov spaces and splitting subspaces

The exact laws for stacks of Krylov sketches on the whole space are published results in another notation. A stack of d seeds with m rows is injective on the whole space exactly when the seeds generate it under Z with polynomials of degree below m. [Brent, Gao and Lauder 2003](https://doi.org/10.1137/S089548010139388X) give this probability for m = n in closed form from the invariant factors; it is zero below the number of invariant factors. For m below n the count is Niederreiter's problem of splitting subspaces ([Niederreiter 1995](https://doi.org/10.1006/ffta.1995.1002) (not read in full)). It was solved for irreducible χ by [Chen and Tseng 2013](https://doi.org/10.1016/j.ffa.2013.05.006) (not read in full), for a cyclic nilpotent Z by [Aggarwal and Ram 2022a](https://doi.org/10.1016/j.ffa.2021.101982), and for every operator, through q-Whittaker functions, by [Ram 2026](https://doi.org/10.1017/fms.2026.10193). Theorem 7.1 of Ram is the probability that k vectors generate the space with degrees below ℓ. So the law of R26 on the whole space, the mean length of R36 and the whole-space counts of test E42 have closed forms that the report does not use.

The existence part of R42 for equal row counts is also known. A splitting subspace of dimension m exists exactly when Z has at most m nonconstant invariant factors ([Aggarwal and Ram 2022b](https://doi.org/10.1016/j.ffa.2022.102081), Corollary 2.4, from [Knüppel and Nielsen 2003](https://doi.org/10.1016/S0024-3795%2803%2900656-6) (not read in full)). R42 adds unequal row counts and row counts that do not divide n, and for those the report's citation of Rosenbrock stands.

The quantity D\_m(U) that drives R2 is the profile of U. [Bender and others 1992](https://doi.org/10.1016/0097-3165%2892%2990093-A) (not read in full) count the subspaces of each profile for irreducible χ and for one nilpotent block, and [Prasad and Ram 2025](https://doi.org/10.1016/j.ejc.2024.104060) (not read in full) for diagonal matrices with distinct eigenvalues. With these counts the sums S\_d of R2 on the whole space become formulas instead of enumerations, and the proportions in R29 and R33 can be checked against them.

For the readout laws the nearest prior work is the exact analysis of Wiedemann's method. [Harrison, Johnson and Saunders 2016](https://doi.org/10.1016/j.jsc.2015.06.005) give the probability that a block projection keeps the minimal polynomial, one primary component at a time, and [Harrison, Johnson and Saunders 2022](https://doi.org/10.1016/j.jsc.2021.06.005) (not read in full) extend it to the leading invariant factors. A2(5) and R23 are one-sided cases of the same kind. The same paper shows that a modest block of projection vectors gives a high success probability even over the field with two elements. Blocking is thus a published remedy for small fields, where the report names only the extension field before it introduces the stacked seeds of R26. [Kaltofen 1995](https://doi.org/10.1090/S0025-5718-1995-1270621-1) (not read in full) and [Villard 1997](https://doi.org/10.1145/258726.258742) (not read in full) analyse the ranks of block Krylov matrices over large fields with the Schwartz–Zippel lemma, the method of R12 to R14. [Eberly and others 2007](https://doi.org/10.1145/1277548.1277569) (not read in full) prove that efficient block projections exist over sufficiently large fields, the question behind R42 and R53.

Three further papers belong in the sources. The count of nonsingular Toeplitz matrices behind R33 and A19(iii) is also in [Kaltofen and Lobo 1996](https://doi.org/10.1145/236869.237081) (not read in full), as [Ghorpade and Ram 2011](https://doi.org/10.1016/j.ffa.2011.02.008) (not read in full) note. [Brent and McKay 1987](https://doi.org/10.1016/0012-365X%2887%2990117-8) (not read in full) treat ranks of random matrices over Z/m, the setting of R5. [Neumann and Praeger 1995](https://doi.org/10.1112/jlms/52.2.263) (not read in full) study how many matrices over a finite field are cyclic, which is the standing hypothesis of the report.

### Rank condensers and subspace designs

R54 in its general form is Lemma 3.10 of [Forbes, Saptharishi and Shpilka 2014](https://doi.org/10.1145/2591796.2591816). That lemma takes any matrix in which every r columns are independent and any diagonal matrix of distinct monomial weights. It finds the unique lightest set of columns by the same greedy argument and bounds the bad parameters by the largest weight of an r-set minus the smallest. The bound by the width of each subspace is a one-line refinement of it. The report labels the general bound an original consequence.

The count k(n − k) is not Guo's. [Guo 2024](https://doi.org/10.1007/s00037-024-00256-1) states it as Lemma 2.4 without proof. He credits the construction to [Forbes and Shpilka 2012](https://doi.org/10.1145/2213977.2213995) (not read in full), the lemma to the analysis of Forbes, Saptharishi and Shpilka, and its explicit statement to Forbes's thesis. [Forbes and Guruswami 2015](https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2015.800) record the same attribution in their Proposition 6.2 and Corollary 6.3.

The literature has two stronger forms that R54 lacks. The first counts rank loss: summed over all parameters the losses are at most k(n − k), because the rank loss at α is at most the multiplicity of α as a root. Forbes and Guruswami credit this observation to [Guruswami and Kopparty 2016](https://doi.org/10.1007/s00493-014-3169-1) (not read in full). The second treats sketches with t rows, t above k: on seeds that are powers of ω^(t−k+1) the summed loss is at most k(n − k)/(t − k + 1) (their Theorem 2.8). The second follows from R54 in the report's own terms, since a sketch with t rows fails only if t − k + 1 consecutive windows fail. The first needs one line on multiplicities.

The framework itself is missing from the report. Forbes and Guruswami define weak and strong lossless condensers, lossy condensers and subspace designs, and link them to rank-metric codes. The report's loss is their rank loss, its kernel law is the distribution of that loss, and its question of fewer seeds is their question of seed length. [Lokshtanov and others 2018](https://doi.org/10.1145/3170444) (not read in full) use the same matrices, over fields with an element of large order, to truncate linear matroids; that is preservation of every independent set of size k.

### Common complements and rank-metric codes

Simultaneous preservation by an unrestricted sketch is the problem of common complements. A k × n matrix of rank k preserves W\_1, …, W\_t exactly when its kernel is a common complement of them. [Gruica and Ravagnani 2022](https://doi.org/10.1137/21M1428947) bound the number of common complements from both sides (their Theorem 3.6). They also prove that the number of k-spaces meeting two given spaces depends only on the dimension of the intersection (Theorem 2.2), which is the pair law behind R27 and R31.

The same paper quotes [Tingley 1991](https://doi.org/10.1080/0025570X.1991.11977584) (not read in full): q or fewer subspaces of one dimension always have a common complement. With the pencil of R30 this settles the unrestricted case: q subspaces always, q + 1 not always. R51 should be stated against it, since Krylov seeds with squarefree χ manage q − 1.

[Byrne and Ravagnani 2020](https://doi.org/10.1016/j.jcta.2019.105169) (not read in full) count codes through balanced families, in which every nonzero vector lies in equally many members; this is the double count of R10 and R15. The natural generality of R10 is a spread set, of which the multiplications of a semifield are the linear case ([Sheekey 2019](https://doi.org/10.1515/9783110642094-013) (not read in full)). The hypothesis that R10 uses, that h ↦ hc is a bijection, is its definition.

### Schemes, Radon transforms and Krawtchouk zeros

The non-vanishing in R38 is a theorem of 1990. [Chihara and Stanton 1990](https://doi.org/10.1016/0021-9045%2890%2990072-X) prove that the affine q-Krawtchouk polynomials have no integral zeros (their Theorem 6.1), by the argument of the report: one term carries the lowest power of q. They state the purpose in the report's terms, after [Diaconis and Graham 1985](https://doi.org/10.2140/pjm.1985.118.323) (not read in full): a Radon transform on an association scheme is invertible exactly when the polynomial has no integral zero. The report says of this non-vanishing that it "was not found in the sources consulted".

What may remain new in R38 is the case of a set of ranks, the explicit inverse and the reading as the law of a random matrix. Theorem 6.1 has three parameter cases, one of them restricted to half the degrees; the report should say which case covers m × n matrices.

R29 to R33 are harmonic analysis on the Grassmann scheme. A function on k-subspaces whose sums over the subspaces through every line vanish lies in the last eigenspace. This is the theory of [Delsarte 1976](https://doi.org/10.1016/0097-3165%2876%2990017-0) (not read in full), and [Brouwer, Cohen and Neumaier 1989](https://doi.org/10.1007/978-3-642-74341-2) (not read in full) tabulate the eigenvalues. The level law R32 is the decomposition of a variance by eigenspace. The report cites this literature for R34 only.

### Matrix spaces and hardness

The small-field boundary has a complexity-theoretic form that the report does not cite. For a matrix whose entries are constants or parameters, deciding whether some assignment from F\_q is nonsingular is NP-complete ([Buss, Frandsen and Shallit 1999](https://doi.org/10.1006/jcss.1998.1608), Corollary 10). Such a matrix is an affine family in the report's sense. So for affine families no efficiently computable invariant decides whether a good parameter exists over a fixed finite field, unless P = NP. That is a stronger statement than the two examples behind R24 and R25, and the report should say whether it extends to its linear families.

Over large fields the question is Edmonds' problem ([Edmonds 1967](https://doi.org/10.6028/jres.071B.033) (not read in full)). The bound h of R24 is the noncommutative rank, for which polynomial-time algorithms are known ([Garg and others 2016](https://doi.org/10.1109/FOCS.2016.95) (not read in full), and the paper of Ivanyos, Qiao and Subrahmanyam that the report cites). [Derksen and Makam 2017](https://doi.org/10.1016/j.aim.2017.01.018) (not read in full) enlarge a matrix space by blow-ups, a relative of the stacks of R26.

### Recurrence sequences and the Skolem problem

R46 to R48 restate standard facts about recurrence sequences in the notation of windows. The product of linear recurring sequences is one, with the products of the roots as its roots ([Zierler and Mills 1973](https://doi.org/10.1016/0021-8693%2873%2990170-1) (not read in full)), and [Göttfert and Niederreiter 1995](https://doi.org/10.1006/ffta.1995.1016) (not read in full) determine its minimal polynomial over finite fields. The splitting of a sequence into nondegenerate subsequences, with a modulus bounded through the order, is standard; the monograph of [Everest and others 2003](https://doi.org/10.1090/surv/104) (not read in full) is the usual reference, beside Berstel and Mignotte, whom the report cites. The report's own contributions here are the count H of weights and the criterion by one prime (R49).

Hypothesis S goes beyond what the literature proves even conditionally. Its first part holds exactly when the Skolem problem for integer sequences is decidable, which is open; its second part asks in addition for a computable bound on the last isolated zero. [Bilu and others 2022](https://arxiv.org/abs/2204.13417) (not read in full) decide the problem for recurrences with simple roots only, under two named conjectures, and their algorithm returns a certificate for each instance; [Lipton and others 2022](https://doi.org/10.1145/3531130.3533328) (not read in full) study one of these conjectures. Their certificates are of the kind used in R50: residues and p-adic arguments. Deciding whether an integer recurrence has a zero is NP-hard ([Blondel and Portier 2002](https://doi.org/10.1016/S0024-3795%2801%2900466-9) (not read in full)), so "computable" in R35 and R48 carries no bound on cost.

### Character sums as L-function coefficients

The sums A\_j of R39 and R43 are coefficients of a Dirichlet L-function over F\_q\[t\], and the reflection identity is its functional equation. A character ψ of G is an even character modulo χ. Its L-function is 1 − u times a polynomial P of degree n − 2, and the inverse roots of P have absolute value √q ([Keating and Rudnick 2014](https://doi.org/10.1093/imrn/rns220), Section 3; [Rosen 2002](https://doi.org/10.1007/978-1-4757-6046-0) (not read in full) for the theory). Dividing the series by 1 − u shows that the coefficient of u^j in P is the sum of ψ over the monic polynomials of degree at most j, which is A\_(j+1).

Two statements of the report follow at once. The absolute value of A\_(n−1) is q^((n−2)/2), which is the Riemann hypothesis for curves. For n = 4 the criterion of R43 fails exactly when the two zeros of P differ by a cube root of unity. Open question 8 then asks which even characters have such zeros. Equidistribution theorems exist for the zeros of related families of characters ([Katz 2013](https://doi.org/10.1093/imrn/rns143) (not read in full)).

Two neighbours from coding theory are also uncited. The orbit of K\_0 in R39 is a cyclic orbit code ([Trautmann and others 2013](https://doi.org/10.1109/TIT.2013.2274266) (not read in full)). The quotient set of R44 is the kind of object studied for Sidon spaces ([Roth, Raviv and Tamo 2018](https://doi.org/10.1109/TIT.2017.2766178) (not read in full)).

### Sketching, lemmas and formal libraries

A15 and R21 are the exact-arithmetic form of two-sided sketching. The reconstruction is the skeleton decomposition of [Goreinov, Tyrtyshnikov and Zamarashkin 1997](https://doi.org/10.1016/S0024-3795%2896%2900301-1) (not read in full) and the two-sketch scheme of [Tropp and others 2017](https://doi.org/10.1137/17M1111590) (not read in full), and the probe is the check of [Freivalds 1979](https://doi.org/10.1007/3-540-09526-8_5) (not read in full).

Three attributions need care. The polynomial lemma is also due to [DeMillo and Lipton 1978](https://doi.org/10.1016/0020-0190%2878%2990067-4) (not read in full). [Alon and Füredi 1993](https://doi.org/10.1006/eujc.1993.1011) (not read in full) give the sharp count of non-zeros on a grid, the companion of Serre's bound in R41. The minimax argument of R15 is Yao's principle ([Yao 1977](https://doi.org/10.1109/SFCS.1977.24) (not read in full)).

The formal section cites no other formalization. Isabelle has a verified solver for linear recurrences ([Eberl 2019](https://doi.org/10.1145/3293880.3294090) (not read in full)) and a formalization of Jordan normal forms ([Thiemann and Yamada 2016](https://doi.org/10.1145/2854065.2854073) (not read in full)); the report lists the Jordan normal form as absent from Mathlib.

The statements that the AARD paper itself marks "not located" have neighbours too: [Eberly 2004](https://doi.org/10.1145/1005285.1005305) (not read in full) on sampling a null space over small fields, for A26, and [Giesbrecht, Lobo and Saunders 1998](https://doi.org/10.1145/281508.281591) (not read in full) on certificates of inconsistency, for A36.

### arXiv, searched directly

arXiv was searched through its interface for programs on 11 December 2026, with one query for each theme above, sorted by date and by relevance: 620 records in all. The abstracts of the papers below were read. None of the papers was read in full, and each is marked. They add four rows to the Related work table of the Report and change no result.

| Theme | Papers | Bearing on the report |
| --- | --- | --- |
| Krylov spaces and splitting subspaces | [Prasad and Ram 2023](https://doi.org/10.1016/j.ejc.2023.103705) (not read in full) count the splitting subspaces of dimension m for every operator on a space of dimension 2m. [Hayata and Tsushima 2026](https://arxiv.org/abs/2612.01576) (not read in full) count semilinear symplectic splitting subspaces | The first gives R26 on the whole space for stacks of sketches with two rows, for every Z |
| Rank condensers and subspace designs | [Cohen, Doron and Goldgraber 2026](https://arxiv.org/abs/2609.32834) (not read in full), [Guo and others 2026](https://arxiv.org/abs/2604.13431) (not read in full), [Alrabiah, Goyal and Guruswami 2026](https://arxiv.org/abs/2610.36215) (not read in full) and [Brakensiek and others 2026](https://arxiv.org/abs/2611.14909) (not read in full) construct subspace designs, rank extractors and evasive sets; the first two work over fields whose size does not grow with the dimension | R54 needs an element of order at least n. These constructions reach the small fields that it does not, by other means |
| Schemes and Krawtchouk polynomials | [Watanabe 2026](https://doi.org/10.1007/s10801-026-01580-1) (not read in full) finds the eigenvalues of an association scheme on matrices over a Galois ring as bivariate affine q-Krawtchouk polynomials | The setting in which the transform of R38 would be stated over Z/p², next to R5 |
| Matrix spaces | [Iwamasa 2026](https://arxiv.org/abs/2611.31963) (not read in full) bounds the blow-up size that attains the noncommutative rank by the ranks of the coefficient matrices | Related to the Hall bound h of R24 and R42. Whether it settles a case of the conjecture in R42 was not examined |
| Recurrences and the Skolem problem | [Luca, Ouaknine and Worrell 2026](https://arxiv.org/abs/2607.15510) (not read in full): under a strengthening of Cramér's conjecture a nondegenerate sequence has no large zeros, which would make the Skolem problem decidable, and unconditionally the large zeros have density zero. [Bacik and Varonka 2026](https://arxiv.org/abs/2601.18349) (not read in full): the orbit problem for a subspace target and the simultaneous Skolem problem. [Shirandami 2026](https://arxiv.org/abs/2609.32901) (not read in full): explicit bounds for all but a controlled number of sequences | The first is the closest published statement to the bound θ of Hypothesis S, and it is conditional. The second is the question whether several subspaces fail at one shift, which R46 does not decide |
| Random matrices over finite fields | [Dwivedi and Grinberg 2022](https://doi.org/10.1016/j.laa.2022.02.014) (not read in full) count the Hankel matrices of rank at most r with prescribed first entries | Refines the Hankel benchmark of A9 and R33 |
| Schur functions and Jacobi–Trudi determinants | [Blasiak, Dwivedi and Grinberg 2023](https://doi.org/10.1016/j.ffa.2023.102262) (not read in full) compute the probability that a Jacobi–Trudi determinant vanishes for partitions whose parts form an arithmetic progression, and for matrices made of Toeplitz blocks | The setting of A22, A27 and A28. The known values mark A27 as not located in the literature |

No paper found states R2 with relative kernels, the width of a subspace in R54, or the identity tests of R46 for window sequences. A search of titles and abstracts does not show that none exists.

## Results set against the literature

Each row names a result, the report's own label for it, the prior work found and what is left after it.

| Result | Label in the report | Prior work found | What remains |
| --- | --- | --- | --- |
| R54, bound for any G and any weights | Original consequence | Forbes, Saptharishi and Shpilka 2014, Lemma 3.10; the count k(n − k) in Forbes's thesis | The width of each subspace; the reading as windows; the sign rule; A37 with a corrected hypothesis |
| R38, no transform of a rank level vanishes | "Not found in the sources consulted" | Chihara and Stanton 1990, Theorem 6.1 | Sets of ranks; the explicit inverse; the counterexample for relative kernels |
| R26 and R36, stacked seeds: law and mean length on the whole space, repair of small-field failure | Original consequence | Brent, Gao and Lauder 2003, Theorem 5; Chen and Tseng 2013; Ram 2026, Theorem 7.1; blocking in Harrison, Johnson and Saunders 2016 | The law on a proper subspace and for relative kernels; stacks priced by class |
| Linearized sketches of strength ℓ | New construction; R6 classical in kind | The codes of Delsarte 1978, cited in the report, later named after Gabidulin | The reading of the code as a sketch |
| R42, invertible stacks with equal row counts | Classical (Rosenbrock) with a new transfer step | Knüppel and Nielsen 2003, through Aggarwal and Ram 2022b, Corollary 2.4 | Unequal rows; rows that do not divide n; the Hall bound on subspaces |
| R43, reflection identity | Original consequence of R9 | Functional equation of the L-function of an even character | The factorization of the orbit transform; the criterion |
| R29 to R32, balance over lines, level law | Original consequence | Delsarte 1976; Brouwer, Cohen and Neumaier 1989 | The closed forms for Krylov families; the signs for two and three rows |
| R27 and R31, pair law by distance | Original consequence | Gruica and Ravagnani 2022, Theorem 2.2 | The lift law for every distribution |
| R51, any q − 1 subspaces share a seed | Original consequence | Tingley 1991: q subspaces for unrestricted sketches | The Krylov case; the carry principle |
| R10, semifield multipliers | Original consequence | Spread sets; balanced families of Byrne and Ravagnani 2020 | The application to A23 and A24 |
| R15, conservation and minimax value | Original consequence | Count of complements; Yao 1977 | The version for flags, R16 |
| R46 to R48, product, order and period | Proposed or original, classical parts named | Zierler and Mills 1973; Everest and others 2003 | The count H; the linear section; R49 |
| R24 and R25, no invariant of the cut ranks decides | Classical in kind (R24); original consequence (R25) | Buss, Frandsen and Shallit 1999, Corollary 10 | The two examples |
| R21, probe law | Original consequence | Freivalds 1979 | The combination with rank additivity, which the report cites as classical |
| R2, kernel law for any linear family | Classical in kind | Bender and others 1992 and Ram 2026 for the counts of subspaces | Relative kernels; Z/N; the inverse laws |

## Weak points and fixes

The first seven would block acceptance. The rest would come back as required revisions.

| No. | Weak point | Where it shows | Fix |
| --- | --- | --- | --- |
| 1 | Novelty is asserted without a search. | Status legend: "the literature was not searched for earlier appearances". In the status table 56 rows read "Original consequence". | Relabel them "not in list A". Adopt the table above. Add a section on related work. |
| 2 | An open problem is used as a theorem. | R35 and the Sources give Hypothesis S "the same standing as the results of list A". The Skolem problem is open. | Mark A32(a), (b) and every line that depends on them "conditional on Hypothesis S". Lead with R46 to R50, which need none. Compare S with the conjectures used by Bilu and others. |
| 3 | The unification claim is not a theorem. | "Mechanism" and "logically independent" are not defined. R25 excludes only additive and multiplicative functions of three ranks. | Define both terms. State the three proved facts: two separating examples and R25. Cite the NP-completeness result. Call the rest a classification. |
| 4 | The theorems lean on an unpublished source. | Every A-number points to a transcription. The curve of A16 is undefined there. A37 is "corrected" against the transcription only. | State each AARD statement in full where it is used, or drop the cross-reference. Hold the correction of A37 until Section 11 of the paper is compared. |
| 5 | Formal verification is of lemmas. | "99 theorems". The Lean project has five definitions and none of a sketch, a linear family or a relative kernel. Most of its theorems are steps of proofs; few results are stated in full, among them R25 and the equivalence in R21. | Report coverage per result: full, core or none. Formalize R1, R2 and one Krylov statement end to end. Drop the headline count. |
| 6 | The tests are not independent of the proofs. | One author wrote proofs and scripts. Exhaustive enumeration covers small parameters only, and larger cases are sampled. Parts of E39 to E43 use floating point. | Add checks against published formulas, as below. Have a second implementation of two or three tests. Give the range beside each "exact". |
| 7 | Cited theorems were taken at second hand. | Sources: "None was read in full". The constants of the Lang–Weil estimate come from another paper's introduction, Strassmann's theorem from Wikipedia. | Read the six black-box theorems in their sources: Cafure and Matera, Serre, Lech, Strassmann, Gale and Hodge. |
| 8 | R54 lacks the strong and the rectangular forms. | R54 counts failing parameters only, for k rows. | Add: the rank losses sum to at most the width, and a sketch with t rows fails for at most ⌊width/(t − k + 1)⌋ of the seeds spaced t − k + 1 apart. Both hold in the checks below. |
| 9 | The exact laws are sums over all subspaces. | R2, R26, R36 and R37 have as many terms as W has subspaces; no cost is stated. | State the cost. Use the published counts by profile where they exist. |
| 10 | The ranking does not measure use. | [General theorems tab](general-theorems.md): arXiv records that name a theorem in a listing field, or citations of one source paper, whichever is larger. The first row is the NP-completeness of exact cover, ranked by the citations of a paper on 21 problems. | Drop the rank, or rank by one stated measure, such as the number of Mathlib declarations that depend on each theorem. |
| 11 | Counts and history disagree in the text. | "Twelve instances" in the status table, "18" and "20 obstructions" in two sections, 21 rows in the table; "R35 is corrected", "now a theorem". | State each fact once, as it stands now. |
| 12 | Private names hide standard notions. | Kill law, star law, lift law, level law, risk map, three cuts. | Give the standard name at first use: uniform image, complements through a subspace, eigenspaces of the Grassmann scheme, flattening ranks, condenser. |
| 13 | A vocabulary rests on an unreviewed preprint. | R24 to R28. | Cite Strassen and the papers on the noncommutative rank for the same notions. Keep the preprint as a remark. |
| 14 | The scope is narrower than the title. | Every exact law is for linear families over a finite field or Z/N. | Say so in the title or in the first line. |
| 15 | No independent check of the proofs is recorded. | Status legend: "none of these statements has been reviewed independently". | Record who checked which proof, and how. |
| 16 | The hardness in R36 is for arbitrary lists. | The reduction from exact cover uses coordinate maps. | Say that it proves nothing about Krylov stacks, for which R42 gives a formula on the whole space. |

## State of the fixes

All sixteen points were acted on in the revision of 11 December 2026. Four are closed, and twelve leave something that an edit cannot supply.

| No. | What was done | What is left |
| --- | --- | --- |
| 1 | The 56 rows read "Derived here", and the rows with prior work name it. The Report has a Related work section of 19 rows | The search was not exhaustive; MathSciNet and zbMATH were not searched |
| 2 | A32(a), (b) and every line that depends on them are marked conditional: in the Abstract (the Verdict until 15 December 2026), R35, the Status table, the Sources and the Theorem index. The Abstract states what holds without hypothesis (R48, R85) before the conditional statement (R35, R84). Hypothesis S is set beside the conjectures of Bilu and others and of Luca, Ouaknine and Worrell | Hypothesis S itself. Nothing here bears on its truth |
| 3 | A section Mechanisms and independence defines both terms, states three proved facts and cites Buss, Frandsen and Shallit. The rest is called a classification | No proof that the classification is complete, and no separating example for symmetry |
| 4 | The count is 35 of 37. A37 is given as two variants, and nothing is claimed about the lemma of the paper | Section 11 of the paper has to be compared by someone who has it. The curve of A16 is undefined in the known values. The statements of list A are not reproduced in this doc, so a reader still needs the file of known values |
| 5 | The Lean project states R1 and R2 in full for every linear family with relative kernels, and the Krylov kill law and preservation law: file Family, 28 theorems, 127 in all, 86 audited. The Report gives the coverage result by result | Thirty results have proof steps only and twenty have none. The closed form of the Möbius function is not formalized |
| 6 | Test E46 compares R26 with two published formulas, R54 with two published forms, the sums of R43 with identities of an L-function and the counts by profile with a published formula. It repeats R2 in a second implementation that shares no code with the first. The Tests section says what "exact" covers | One author wrote the proofs and the tests. Floating point remains in parts of E39 to E43 |
| 7 | Theorem 5.2 of Cafure and Matera and Serre's letter were read in their sources, Strassmann's theorem and the theorem of Skolem, Mahler and Lech in full expositions. Gale's theorem and Strassmann's theorem are proved in the [Proofs tab](proofs.md) | The papers of Lech, Gale and Hodge did not open. Hodge's theorem is used only for a remark in R47 |
| 8 | Both forms are in R54, with proofs in the [Proofs tab](proofs.md) and checks in E46 | Nothing |
| 9 | R2 states its cost. On the whole space the sum is regrouped by profile and evaluated for n up to 24 in E46 | No count by profile is known for the subspaces of a proper subspace, so the cost there is unchanged |
| 10 | The [General theorems tab](general-theorems.md) lists its rows by the larger count, says that the order is not a ranking, and heads the column "No." | No single measure of use was computed |
| 11 | Each count and each fact is stated once: 21 instances, six combinations, no "now" and no "corrected" | Nothing |
| 12 | The Setting has a table of ten names with the standard notion behind each | The names are still used in the text |
| 13 | The tensor section cites Strassen and the noncommutative rank; the preprint is a remark | Nothing |
| 14 | The first paragraph of the Abstract, which replaced the Verdict on 15 December 2026, states the scope | The title is unchanged |
| 15 | The Formal verification section records who wrote and who checked what | No independent review has taken place |
| 16 | R36 says that the hardness is for arbitrary lists and proves nothing about Krylov stacks | Nothing |

## Checks made for this review

All four checks passed. They are in the script r01\_review\_checks.py, which uses the standard library only and runs in 14 s.

| Check | Cases | Outcome |
| --- | --- | --- |
| R26 for stacks of full sketches against Theorem 5 of Brent, Gao and Lauder | Five matrices over F₂ and F₃, three of them cyclic and two with two invariant factors; one and two seeds | Enumeration, the Möbius sum of the report and the published formula agree as fractions in all 10 cases |
| R26 for two seeds with n/2 rows against the counts of splitting subspaces | Irreducible χ and the shift; n = 4 over F₂ and F₃, n = 6 over F₂ | The three values agree in all 6 cases, for example 15/32 and 160/243 |
| R54 against the strong and the rectangular forms of Forbes and Guruswami | 23,976 subspaces with k rows, 19,476 of them an exhaustive list; 8,850 with more rows | No exception. A rank loss of 2 at one parameter occurs on 17 subspaces, so the strong form says more |
| The sums A\_j as coefficients of an L-function | 295 characters for four polynomials over F₂, F₃ and F₅ | The trivial zero, the absolute value of A\_(n−1), the reflection identity and the size of the zeros hold to 10^−11. Over F₃ the criterion fails at the 8 characters of order 20, where the zeros differ by a cube root of unity |

The absences from Mathlib that the report asserts were also checked again for two items: the commit of 16 November 2026 has no Cauchy–Binet formula and no companion matrix.

## How the sources were read

Twelve papers were read through an automatic account of their full text. They are Brent, Gao and Lauder (the authors' preprint); Ram 2026, Aggarwal and Ram 2022a and 2022b, Forbes and Guruswami, Forbes, Saptharishi and Shpilka, Guo, Gruica and Ravagnani, Harrison, Johnson and Saunders 2016, and Keating and Rudnick (the arXiv versions); Chihara and Stanton, and Buss, Frandsen and Shallit (the authors' copies). For Forbes and Guruswami, for Forbes, Saptharishi and Shpilka and for Guo the account covered the first 100,000 characters. Every other paper is marked where it is cited.

Coverage: the papers read came as automatic summaries of their full text, not the text itself, so check exact wording and numbering against each paper before reuse. The search used the web, arXiv records and Crossref; MathSciNet and zbMATH were not searched, and the citation graph was walked one step from five papers only. One search for an inversion formula matching R34 over finite fields found nothing, which does not show that none exists; arXiv was then searched directly on 11 December 2026, and of the papers that search found only the abstracts were read.
