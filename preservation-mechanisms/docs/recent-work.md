# Recent work and avenues

> **Repository copy.** This is the *Recent work and avenues* tab of the project's working document, revision 12, exported on 15 December 2026. In the text a "tab" is one of the six files of this folder: [Report](report.md), [Proofs](proofs.md), [Theorem index](theorem-index.md), [General theorems](general-theorems.md), [Referee review](referee-review.md), [Recent work and avenues](recent-work.md). The Lean project that the text calls `aard_lean_project.zip` is the folder [`lean/`](../lean/); the test scripts E1 to E61 and their log belong to the folder `tests/`, and the top-level [README](../README.md) says what is in the repository. Display formulas are LaTeX; [pdf/recent-work.pdf](pdf/recent-work.pdf) is a typeset copy.

15 December 2026

This tab records what was found on 15 December 2026 about the source of list C of the AARD known values, the publications around it, and the directions they open for the [Report tab](report.md). It adds no result to the Report. Where it draws on the known values it uses list C only: items C0, C18, C20, C31, C32 and C40.

## The source and its formal proofs

List C was compiled on 8 December 2026 from an archive of 41 Lean files, which the known values call "the archive of formal statements supplied to the author". The archive is public. It is `statements_only.tar.gz`, released on 7 December 2026 by Levent Alpöge. His announcement says that the results were obtained with a colleague, whom he does not name, and with heavy use of Claude. It lists eight items, from abc over number fields to the decidability of Skolem's problem, and says that the proofs would be released later. Each file defines a proposition `Statement` and leaves its proof out.

The proofs followed within a week.

| Date (2026) | Event | Where it is recorded |
| --- | --- | --- |
| 20 November | Note and Lean archive for the Riemann hypothesis and its form for Dirichlet L-functions, about 17 million lines | [Statement of the Lean FRO and the Mathlib Initiative](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/), 21 November, for Mathlib's `RiemannHypothesis` |
| 7 December | 41 Lean statements without proofs, 69,913 bytes, SHA-256 beginning 8320c39d | [The archive](https://alpo.ge/statements_only.tar.gz); [a description of the 41 files](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/alpoge-statements.pdf), draft 0.5 of 7 December, written by Claude and audited by two other models |
| 12 December | Proofs sent to Andrew Sutherland: 15 Lean projects, 100,327 modules, 14,577,554 lines | [Verification page](https://math.mit.edu/~drew/alpoge-anon-claude/index.html) |
| 13 December, 07:11 UTC | RFC 3161 timestamps of the 14 source tarballs | Same page; [unofficial mirror](https://github.com/Deicyde/alpoge-dec14) |
| 14 December, 16:28 UTC | Last update of the verification page; all checks finished | Same page |

The verification page reports that all 41 published statements are proved. For 26 of them the proved theorem is the published statement, and for 15 it is the named parts of the statement. Every target depends only on Lean's three standard axioms, Lean's kernel accepts it, and independent checkers were run on each project. The page names one limit itself: whether the statements say what is intended is a separate question, which it does not settle. Two more limits are visible in the posted source. The identifiers in the proofs are machine-made strings, so that the theorem proving `SkolemProblem.Statement` is `w106464.w765667`, and no written account of the proofs was found on 15 December 2026. Nothing was built or checked here.

Other work of the same source has a Lean proof: the Riemann hypothesis and its form for Dirichlet L-functions, in the release of 20 November, and a finite-time singularity for the three-dimensional Euler equations ([Alpöge, Buckmaster and Coiculescu 2026](https://arxiv.org/abs/2611.26772) (not read in full); its arXiv record describes it as Lean formalized). No result of the Report uses either.

## Hypothesis S after 14 December

Hypothesis S is no longer a bare assumption: three of the seven parts of `SkolemProblem.Statement`, item C32, are Hypothesis S with explicit functions. The file was read again in full, in the copy that the verification page checked. It imports only Mathlib, it defines an integer recurrence by iterating one step map, and it contains no auxiliary object whose meaning could be in doubt. Its part `skolemBound_explicit` says that a recurrence of order N, with coefficients and initial values bounded by M, that has a zero has one at an index at most θ(N, M). Its part `computable_skolemExplicit` says that θ is computable. Its part `skolemZerosPeriodic_explicit` says that beyond θ(N, M) the vanishing of a term depends only on its index modulo ψ(N). These are clauses (1) and (2) of Hypothesis S, with

```math
\psi(N)=\bigl((2\,N!)^{\,N!+1}\bigr)!,\qquad \theta(N,M)=(N+1)\,P\,(T+1)+N+P ,
```

where F = N!, P = ψ(N), R = N² (M + 1)^P (2P)^N F (N^N (M + 1)^N)^N, and

```math
T=(N+1)(F+1)\,2^{2^{\tau_4(2N+F+440)}}\bigl(1+P(M+1)+NR+2(N+1)(F+1)F^{3}(M+2)\bigr)+R+1,\qquad \tau_0(x)=x,\quad \tau_{h+1}(x)=2^{\tau_h(x)} .
```

A second Lean development states the hypothesis itself. The theorem `Audit.uniform_bound` of [Baccetti and GPT-6.3 Astra](https://github.com/fcescob/skolem), released on 13 December, asserts computable functions P and B with clauses (1) and (2), for Mathlib's own notion of a linear recurrence. Its proof rests on the arithmetic Jacobian estimate of OpenAI's manuscript on Vojta's conjecture, which is itself in Lean. It comes with a written paper and a verification script. The script was not run here, and the paper was not read in full.

**What changes for the Report.** A32(a) and (b), and the statements of R35 that use θ, now rest on a statement with a kernel-checked proof, and A32(b) has an explicit bound.

**What does not change.** The bound has no practical use: for N = 2 the factor 2^(2^τ₄(446)) alone is a tower of six exponentials. The certificates of R50 remain the only way to settle an instance in practice. The period ψ(N) is also far larger than needed, since R48 gives the period ψ\*(N) without a hypothesis and ψ\*(N) divides ψ(N). The results stay marked conditional, as the known values require for list C, until the proof has been checked here or an account of it that people can follow is available.

## Publications found

### Readings of the 41 statements

Three public documents read the statements themselves, and on the two Skolem files they agree with the reading used here. The [description of the 41 files](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/alpoge-statements.pdf) notes that the internal names show the Skolem statements to be deduced from the subspace statement, lists redundancies among the files, and says that its authors did not compile them. [Subbarao's report](https://github.com/muralisubbarao2/Ram-Companion-Calculus-for-the-Announced-Skolem-and-Positivity-Statements) of 8 December (77 pages, prepared with language models, not read in full) studies the two Skolem files with companion matrices. It gives exact universal periods for the orders up to 6 and an explicit sign threshold for at most three dominant roots, and it proves none of the 41 statements. A [research repository on absolute shtukas](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering) (not read in full) derives consequences of the released statements. Among them are two conditional algorithms for the whole zero set of a recurrence, effective unit equations, an effective form of the Mordell–Lang theorem for tori, consequences of the extended Riemann hypothesis for primitive roots, and the model checking of linear dynamics.

### Other accounts of an effective Skolem theorem

Between 12 and 14 December at least four more accounts of an effective Skolem–Mahler–Lech theorem were posted. All were produced with language models and none is refereed. [Baccetti and GPT-6.3 Astra](https://github.com/fcescob/skolem) give a paper and Lean proofs built on OpenAI's manuscript on Vojta's conjecture, including positivity for simple recurrences. [Jian and He 2026](https://arxiv.org/abs/2612.20482) (not read in full) derive decidability from the tensor geometry of the OpenAI preprint that R24 to R28 use for vocabulary, starting from one computer-checked assertion that excludes a four-terminal crossing rule. Two further repositories announce a written reduction to OpenAI's effective Vojta theorem ([alexlegeartis/SkolemProblem](https://github.com/alexlegeartis/SkolemProblem)) and a Lean formalization ([OurGoldbachProofs/integer-skolem-lean](https://github.com/OurGoldbachProofs/integer-skolem-lean)); both were seen in search results only. Before December the reviewed literature had decidability up to order 4 and conditional results. A [survey of July 2026](https://people.mpi-sws.org/~joel/publications/skolem_and_positivity_survey26.pdf) by Bacik, Karimov, Luca, Nieuwveld, Ouaknine, Purser and Worrell (not read in full) is the natural reference for that state, and the Report does not cite it yet.

### OpenAI's manuscripts on the same problems

OpenAI's [collection](https://github.com/openai/math) treats several problems of list C by a different route. On 11 December it added manuscripts on abc, on Vojta's conjecture and Bombieri–Lang, on Zilber–Pink for mixed Shimura varieties and on the extended Riemann hypothesis, with Lean challenge files of its own. Its history file points to the archive of 7 December. Twelve identifiers of list C that were searched for do not occur in its Lean library, so the two bodies of work appear to be separate. Its transcendence family grows out of the tensor preprint of 24 November and includes a manuscript on the p-adic Schanuel conjecture, which is one of the two conjectures under which the Skolem problem for simple sequences was known to be decidable ([Bilu and others 2022](https://doi.org/10.4230/LIPIcs.MFCS.2022.20) (not read in full)). The collection has no manuscript on the Skolem problem itself. Its own README calls the manuscripts raw research data and says that results without a Lean proof could have issues. Two later works combine the two routes or build on OpenAI's: [Liu 2026](https://arxiv.org/abs/2612.21460) (not read in full) proposes another proof of the extended Riemann hypothesis, and the [three drafts of 13 and 14 December](https://github.com/Rogerhu12/math-preprints) on abelian surfaces, periods and Laver tables have no contact with the Report.

### The release of 20 November

The release on the Riemann hypothesis has a literature of its own. It has no mathematical contact with the Report, but it shows how a statement with a kernel-checked proof is being treated. An independent build examined the objection that one predicate in the archive is trivially true ([Schiller 2026](https://arxiv.org/abs/2611.37492) (not read in full)), and a distributed human audit is being organized ([arXiv:2612.08225](https://arxiv.org/abs/2612.08225) (not read in full)). Written accounts exist: [Banks 2026](https://arxiv.org/abs/2612.09198), [Holtz 2026](https://arxiv.org/abs/2612.03144) and [Liu 2026](https://arxiv.org/abs/2611.38136) (none read in full). At least one paper already uses the result as a theorem ([Yu 2026](https://arxiv.org/abs/2612.07562) (not read in full)).

## Avenues not yet investigated

Nine directions came out of this reading. All concern the windows of one sequence over the integers, which is where the Report meets the new work: its results over finite fields and over Z/N are untouched. The first seven are concrete, and the last two need reading before anything can be claimed.

|  | Avenue | What the recent work supplies | State in the Report | Standing and effort |
| --- | --- | --- | --- | --- |
| 1 | An explicit R35 and a formal link | θ and ψ are explicit in C32, and `Audit.uniform_bound` states Hypothesis S itself | R35 uses θ without a formula, and the Lean project has no link to the statement | Small: restate A32(b) with θ, and add a short Lean file that derives Hypothesis S from `SkolemProblem.Statement`. A local replay of the posted proof needs Lean 4.34.1 and many hours. List C |
| 2 | Everything algebraic along the shifts | The part `SkolemZeroSet` of C32 with [Luca, Ouaknine and Worrell 2022](https://doi.org/10.1007/978-3-031-15839-1_1) (not read in full): the truth values of polynomial equalities along a linear orbit form a computable, ultimately periodic word. A note of the shtukas repository spells this out for the released statement | R35 computes the failing shifts only. R46 decides simultaneous preservation. The Related work row on simultaneous failure says "Nothing" | Small. It would give the rank of the window on W at every shift, the simultaneous failure of several subspaces, and patterns in time. List C |
| 3 | Signs of windows | C31: computable sign thresholds on each class, and positivity decided for simple recurrences. Part of it is known (Ouaknine and Worrell, [2013](https://doi.org/10.1137/1.9781611973402.27) and [2014](https://doi.org/10.1007/978-3-662-43951-7_28), not read in full) | R28, R50 and R54 treat signs with a dominant product or by the rule of signs. The word positivity does not occur | Moderate. It would decide whether every window has a positive determinant on W when the products are distinct and nonzero. List C |
| 4 | A sharper universal period | Exact universal periods 1, 1, 12, 12, 120, 120, 2520 for the orders 0 to 6, stated as proved in Subbarao's report; background in [Yokoyama, Li and Nemes 1995](https://doi.org/10.1145/220346.220357) (not read in full) | R48 proves the period ψ\*(N) = lcm{r : φ(r) ≤ N(N − 1)}, which is 12, 2520, 720720 and 6,983,776,800 for N = 2 to 5 | Small, and no hypothesis. A check is reported below |
| 5 | Reach of the residue certificates | C20, the extended Riemann hypothesis, gives densities of the kind of Artin's conjecture ([Lenstra 1977](https://doi.org/10.1007/BF01389788) (not read in full)) and bounds for least primes | R49 assumes χ primitive modulo p and R50 works modulo p. How often such primes exist, and how large the least one is, is not stated. Whether a window sequence without failing shift always has a residue certificate is the Skolem conjecture for windows; E43 found one for 98 of 136 instances | Moderate. List C for the densities |
| 6 | Several commuting multipliers | [Laurent 1984](https://doi.org/10.1007/BF01388597) (not read in full): the solutions of an exponential equation in several exponents form finitely many cosets of subgroups. The shtukas repository derives effective versions from the released subspace statement | The Report has one multiplier Z. Windows S·Z₁^(m₁)⋯Z\_t^(m\_t) are not treated | Moderate to large. The effective part depends on list C |
| 7 | Up to three dominant products | Classical effective results for at most three dominant roots ([Mignotte, Shorey and Tijdeman 1984](https://doi.org/10.1515/crll.1984.349.63), [Vereshchagin 1985](https://doi.org/10.1007/BF01156238), neither read), with an explicit threshold in Subbarao's report | R50 gives an explicit last failing shift when one product is dominant | Small to moderate, and no hypothesis |
| 8 | Families of subspaces | C40, the Zilber–Pink statements, whose Lean file was not read; [Dill and Ottolini 2026](https://arxiv.org/abs/2612.22379) (not read in full) | R48 describes the subspaces that fail on a whole class. Isolated failing shifts in a family of subspaces are not studied | Large and speculative. Whether C40 covers tori must be read from its file first |
| 9 | From tensor geometry to recurrences | Jian and He derive their theorem from the crossing rule of the tensor preprint. OpenAI's manuscript on arithmetic tensor geometry (abstract read) prices a shared index when an error divisible by a power of two is allowed | R28 notes that the Pascal matrix of the crossing identity is a Krylov matrix. R83 measures an interface over Z/2^k in fractions of a symbol. Open question 7 asks for invariants beyond the cut ranks | Reading only. Both sources are long and unreviewed |

**The check for avenue 4.** For every monic integer polynomial of degree N with the other coefficients in a box, the orders of the roots of unity among the quotients of two roots were computed exactly, from the characteristic polynomials of powers of the companion matrix. The least common multiple of all orders found is 12 for N = 2 (169 polynomials, coefficients up to 6 in absolute value), 12 for N = 3 (729 polynomials, up to 4), 120 for N = 4 (6,561 polynomials, up to 4) and 120 for N = 5 (3,125 polynomials, up to 2). These are the values of Subbarao's report. A search in a box bounds the universal period from below only, so it confirms that the values are attained and not that they are exact. For N from 3 on, ψ\*(N) is far from sharp.

### What was done with the avenues

Later on 15 December 2026 the first eight avenues were taken up. The results are R84 to R91 in the Report, in the section Additions of 15 December 2026, second set, with their proofs in the [Proofs tab](proofs.md) and the tests E53 to E58. The table says what each avenue gave and what it leaves open. Results that use list C stay conditional.

|  | Outcome | Left open |
| --- | --- | --- |
| 1 | R84: beyond θ the failing shifts are exactly the whole classes of R48, so every isolated failing shift is at most the explicit θ of C32. A Lean file derives Hypothesis S from three parts of C32, taken as a hypothesis. Conditional on list C | The posted proof of C32 was not replayed |
| 2 | R86: the rank of the window, simultaneous failure and every polynomial condition are periodic up to finitely many shifts, with a modulus read from the eigenvalues, and the periodic part is found by identity tests without hypothesis | The finite part is conditional on C32 |
| 3 | R87: the orientation is decided by the dominant products: constant or alternating with one, changing for ever when none is positive. The general decision is conditional on C31 and C32 | Z that is not diagonalizable |
| 4 | R85: the period divides a number W(n) that depends on the size of Z alone, 12, 12, 120, 2520, 5040 for n = 2 to 6, and the least universal period is 12, 12, 120, 120, 2520 for the orders 2 to 6, with proof. No hypothesis | Order 7: between 2520 and 720720 |
| 5 | R88: a residue certificate exists only when no integer shift fails, the negative ones included. In 240 instances all 181 of that kind have one, 41 of them only at a prime above 23 and one only with two primes. R49 needs det Z to be a primitive root modulo p | The Skolem conjecture for window sequences; densities |
| 6 | R89: recurrences in each exponent, a box test and a simplex test, and failure along a lattice direction without roots of unity | Effective bounds, which depend on list C; which subspaces fail along a line |
| 7 | R90: C(a, a\_1) dominant products for a subspace in general position, hence the spectra with at most three | An explicit last failing shift |
| 8 | R91: in a pencil one member fails at each shift, and failing twice is an equation in two exponents. The file of C40 was read in part | Nothing is derived from C40 |
| 9 | Not taken up beyond the abstract of the draft of Jian and He | Reading both sources |

## Checked and set aside

Most of list C has no contact with the Report. That holds for the statements on abc, Szpiro's conjecture, heights, Mordell, Shafarevich, Faltings, Vojta, Bombieri–Lang, torsion, Serre's uniformity question, class groups, polynomial values and sum–product. They were judged from their titles and from the published description, not from their Lean files.

Three families of OpenAI's collection lie near the Report and were not read: identity testing for noncommutative formulas (family 116), primitive roots for every admissible base (family 029) and the singularity of symmetric random sign matrices (family 239). The first could bear on the identity tests of R46 to R50 and the second on avenue 5.

No publication was found that cites the paper on random Krylov matrices or the repository of these findings. A search of arXiv for Krylov matrices over finite fields returned no paper submitted since mid-October 2026.

## Coverage

The search of arXiv finds papers that name the source in their title, abstract or author list, up to 15 December 2026; a paper that cites it only in its references is not found that way. The two statement files on recurrences were read in full. The verification page and the description of the 41 files were read as automatic summaries of the pages, so an exact figure should be checked on the page before it is reused. Every other item was read in its abstract or its README only, as marked. No Lean proof was built or checked here.
