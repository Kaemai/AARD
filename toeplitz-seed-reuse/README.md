[← All findings](../README.md)

*For independent review · updated 2 December 2026*

# Reusing one Toeplitz seed: an exact rule for joint uniformity

When one random Toeplitz seed hashes several fixed inputs, the outputs are jointly uniform exactly when the inputs satisfy no polynomial relation of degree below the output length; otherwise they fall short of uniform by an exact amount. Shifted copies of an input are the simplest failure, and the number of inputs one seed can serve is at most the seed length divided by the output length. For random inputs the proof gives the exact share of tuples that work. The algebra and the subspace count behind these results are published; offered here for independent review is their statement for hashing, with a complete proof, verification scripts and machine-checked proofs of the rule.

Produced using Claude Mythos 5.2 (Anthropic) to execute and run the generator architecture built by Kareem Ibrahem, within his AARD protocol (Arithmetic Abstraction and Relational Discovery).

## The statement

Let *p* be prime and let the seed *t* be uniform on F<sub>p</sub><sup>m+k−1</sup>. Let *S* be the *k* × *m* Toeplitz (Hankel) matrix *S*\[*i*\]\[*j*\] = *t*<sub>i+j</sub>, and let *u*<sub>1</sub>, …, *u*<sub>d</sub> be fixed inputs in F<sub>p</sub><sup>m</sup>, read as polynomials of degree below *m*. It is classical that *S·u* is uniform for one nonzero input. For several inputs under the **same** seed:

1.  **(i)**The outputs (*S·u*<sub>1</sub>, …, *S·u*<sub>d</sub>) are uniform on a subspace of dimension *D*, the rank of the *k·d* shifted inputs *x*<sup>i</sup>·*u*<sub>l</sub> (*i* \< *k*). Their statistical distance from uniform is exactly **1 − p<sup>D − kd</sup>**.
2.  **(ii)**They are jointly uniform exactly when no polynomials *f*<sub>1</sub>, …, *f*<sub>d</sub> of degree below *k*, not all zero, satisfy ***f*<sub>1</sub>*u*<sub>1</sub> + … + *f*<sub>d</sub>*u*<sub>d</sub> = 0**.
3.  **(iii)**For the hash *h*(*x*) = *S·x* + *c* with *c* uniform, the values at *x*<sub>0</sub>, …, *x*<sub>d</sub> are jointly uniform exactly when the differences *x*<sub>l</sub> − *x*<sub>0</sub> satisfy (ii). The family is pairwise independent, and (*d*+1)-wise independent exactly on tuples without such a relation.
4.  **(iv)**If *u*<sub>2</sub> = *x·u*<sub>1</sub> (the input shifted one place), then *S·u*<sub>2</sub> is *S·u*<sub>1</sub> shifted one place under every seed: the outputs share *k* − 1 symbols and their distance from uniform is 1 − *p*<sup>1−k</sup>. Linearly independent inputs are therefore not enough.
5.  **(v)**Two inputs are jointly uniform exactly when their ratio *u*<sub>1</sub>/*u*<sub>2</sub>, in lowest terms, has numerator or denominator of degree at least *k*. A jointly uniform tuple of *d* inputs exists exactly when *k·d* ≤ *m* + *k* − 1.

## Materials

*PDF · 1 page*

### Summary

The statement, why it holds, an example to check by hand, how to verify it, and related published work.

[Open](files/Toeplitz_seed_reuse_summary.pdf)

*PDF · 14 pages*

### Complete proof

Version 4. The main theorem, the classification of bad inputs, existence and the exact count of good inputs, the general principle for seed-linear families, and an application to the hash used by network cards.

[Open](files/Toeplitz_seed_reuse_proof.pdf)

*LaTeX source*

### Proof source

For reviewers who want to annotate or rebuild the proof.

[View](files/Toeplitz_seed_reuse_proof.tex)

*Python 3 · 143 lines*

### Verification script: the main rule

`verify_toeplitz.py`

Tests statements (i)–(iv) against enumeration of every seed. No packages; about a second.

[View](files/verify_toeplitz.py)

*Python 3 · 418 lines*

### Verification script: classification and counts

`verify_toeplitz_structure.py`

Tests (v) and Sections 5–7 of the proof: the classification, existence, counts and the published formulas they rest on, and cyclic and negacyclic families. About ten seconds.

[View](files/verify_toeplitz_structure.py)

*Python 3 · 237 lines*

### Verification script: network-card application

`rss_seed_reuse_example.py`

The application below. Implements the network-card hash, reproduces its published test values, and checks every figure. No packages; about fifteen seconds.

[View](files/rss_seed_reuse_example.py)

*Lean 4 · 6 files · 2,303 lines*

### Machine-checked proofs: Lean files

Formal proofs of statements (i)–(v), the exact count of jointly uniform pairs, the bound for random inputs, and more. Lean 4.14.0 with Mathlib. One file per topic:

[Main rule](files/Toeplitz.lean "Toeplitz.lean") · [Distance, hash, existence](files/ToeplitzExtra.lean "ToeplitzExtra.lean") · [Two inputs](files/ToeplitzPairs.lean "ToeplitzPairs.lean") · [Counting solutions](files/ToeplitzSolutions.lean "ToeplitzSolutions.lean") · [Random inputs](files/ToeplitzRandom.lean "ToeplitzRandom.lean") · [General families](files/ToeplitzGeneral.lean "ToeplitzGeneral.lean")

*Zip archive*

### Lean project to rebuild the proofs

`toeplitz-lean.zip`

All six Lean files with the build configuration, an axiom check, and a table matching each theorem of the proof to its Lean name.

<a href="files/toeplitz-lean.zip" download="">Download</a>

*Text file · SHA-256*

### Checksums for every file

`SHA256SUMS.txt`

SHA-256 fingerprints of every file above, so a copy received elsewhere can be matched to this one.

[View](files/SHA256SUMS.txt)

## How to verify it independently

1.  **Read the script.** Both files are plain Python 3 with no packages, short enough to read in full. For each test case they enumerate **every** seed (or every input), tabulate what happens, and compare with the formula. The enumeration never uses the formula, and the rank routine never sees a seed.

2.  **Run it.** Download both files into one folder and run:

        $ python3 verify_toeplitz.py
        (i), (ii): 280 cases over F_2, F_3, F_5; ...; mismatches: 0
        (iii): 100 tuples of inputs to h(x) = S x + c; mismatches: 0
        (iv): 96 shifted pairs; mismatches: 0
        page example: 8 of 16 output pairs occur, distance 1/2
        RESULT: every claim confirmed

        $ python3 verify_toeplitz_structure.py
        A  relations ... count the defect: 150 cases, mismatches: 0
        B  pairs: defect = max(0, k - e) ...: 2698 pairs, mismatches: 0
        C  any d: d - 1 indices ...: 272 tuples, mismatches: 0
        D  existence exactly when k d <= m + k - 1 ...: mismatches: 0
        E  count of jointly uniform tuples ...: mismatches: 0
        F  primitive relations ...: mismatches: 0
        G  cyclic and negacyclic matrices ...: mismatches: 0
        H  proof of Theorem 8: the 1992 formulas ...: mismatches: 0
        RESULT: every claim confirmed

    A number after the file name draws different random cases (`python3 verify_toeplitz.py 12345`). The structure script also takes `--long` for larger exhaustive counts.

3.  **Or check without our code.** Two short routines of your own suffice: the rank of the shift matrix modulo *p*, and a loop over all seeds that tabulates the joint output.

## Machine-checked in Lean

Statements (i)–(v) have formal proofs checked by the Lean 4 kernel, with no unproved steps and no axioms beyond Lean's three standard ones. What a reviewer still has to judge is whether the formal definitions and statements say what the page says; they are short, and the README in the zip maps each one to the proof.

**Covered.** Theorem 1 in full, with all three distance formulas. Proposition 2 (relations are equations among outputs). Theorem 3 in full (the two-input classification). Theorem 5 (existence exactly when *k·d* ≤ *m* + *k* − 1). Proposition 6: the number of jointly uniform pairs is (*q*<sup>m</sup> − *q*<sup>k</sup>)(*q*<sup>m</sup> − *q*<sup>k−1</sup>). Lemma 5. Theorem 7: at most a share (*q*<sup>d</sup> − 1)/(*q* − 1) · *q*<sup>(d−1)(k−1) − m</sup> of all tuples of *d* inputs fails to be jointly uniform. Theorem 9 for any seed-linear family.

**Three shorter proofs.** Formalizing Proposition 6, Lemma 5 and Theorem 7 produced arguments simpler than the first written ones; all three are now in Section 6 of the proof. The one for Proposition 6 rests on a duality: a pair of inputs and any relation between them are jointly uniform at exactly the same output lengths.

**Not covered.** Theorem 4 (minimal indices; published algebra), the exact count of Lemma 4, and Theorem 8 (the exact number of jointly uniform tuples of any size), which rests on a published 1992 theorem. Nothing formalized depends on any of these.

    $ lake exe cache get && lake build
    $ lake env lean Check.lean
    'Toeplitz.jointly_uniform_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
    ...

## An example to check by hand

*p* = 2, *m* = 3, *k* = 2, so the seed has four bits *t*<sub>0</sub>*t*<sub>1</sub>*t*<sub>2</sub>*t*<sub>3</sub>. Take *u*<sub>1</sub> = 1 + *x* = (1, 1, 0) and its shift *u*<sub>2</sub> = *x* + *x*<sup>2</sup> = (0, 1, 1). Then

    S·u1 = (t0 + t1,  t1 + t2)
    S·u2 = (t1 + t2,  t2 + t3)

The two outputs always share a bit. Only 8 of the 16 output pairs occur, each for two seeds: *D* = 3, *k·d* = 4, distance 1 − 2<sup>−1</sup> = 1/2. The relation of (ii) is *f*<sub>1</sub> = *x*, *f*<sub>2</sub> = 1.

By contrast *u*<sub>1</sub> = 1 and *u*<sub>2</sub> = *x*<sup>2</sup> give (*t*<sub>0</sub>, *t*<sub>1</sub>) and (*t*<sub>2</sub>, *t*<sub>3</sub>): jointly uniform, *D* = 4.

## An application: one key, many connections

Network cards use a Toeplitz hash with one key on every connection. To spread incoming connections over receive queues (receive-side scaling), a card hashes the addresses and ports of each packet to 32 bits under a fixed 40-byte key, and the lowest bits of the hash pick the queue. This is the matrix *S* of the statement with *p* = 2: the key is the seed and the connections are the inputs. The figures below are for 128 queues (*k* = 7) and IPv4 addresses with TCP ports (*m* = 96). Probabilities are over a uniformly random key.

- **Random connections.** Fourteen random connections get exactly independent, uniform queue numbers with probability 0.9388, thirteen with 0.9995, and twelve with 1 − 3.8 × 10<sup>−6</sup>. No set of fifteen ever does.
- **One client, one server.** For connections that differ only in the source port, the queue numbers relative to the first can be independent for at most four connections. Four random ports achieve it with probability 0.6152, three with 0.9971. Sixteen consecutive ports all land on one queue with probability 2<sup>−10</sup>, against 2<sup>−105</sup> for independent queue numbers.
- **A hidden relation.** The script builds three ordinary-looking connections of which any two have exactly independent queue numbers. Yet for every key, the queues of two of them leave the third only 16 of the 128 queues.

**What uses the rule in this form.** The ranks behind the second and third items can be computed from the published algebra; that a rank fixes the joint distribution of the queue numbers is statement (i). The probabilities for random connections and random ports cannot be read from that algebra, which shows full rank for generic inputs over the real and complex numbers. Over a two-element field they come from Theorem 8 of the proof.

    $ python3 rss_seed_reuse_example.py
    0  published values reproduced (51ccc178, 323e8fc2) ...: True
    1  N random connections ... N = 14: 0.938794 ... check ...: True
    2  ... differ only in the source port ... N = 4: 0.6152 ... check ...: True
    3  Source ports 40000 to 40015: rank ... 10, against 28 ... check ...: True
    4  Three connections with a hidden relation ... 16 of 128 ...: True
    RESULT: every check passed

These are statements about a random key, whereas a card keeps one key. They describe how connections are spread and are not a security claim. The hash and its test values are from Microsoft's Windows driver documentation (RSS hashing functions); the use of the lowest bits of the hash, and the 128-entry table, are from the DPDK programmer's guide (Toeplitz hash library). Details are in Section 8 of the proof.

## What we ask of a reviewer

1.  Is the statement correct as written, are the proofs sound, and do the Lean statements say what the written ones do?
2.  The algebra behind the rule is published (see below). Has its reading for hash outputs, statements (i)–(iv), been previously stated in any established literature?
3.  Does it bear on reusing one Toeplitz seed across blocks in privacy amplification or randomness extraction? The statement concerns fixed inputs and is not itself a security claim.
4.  Theorem 8 of the proof derives the exact number of jointly uniform tuples from a 1992 theorem of Bender, Coley, Robbins and Rumsey on subspaces. Is the derivation sound, and has this count been previously stated for Toeplitz matrices in any established literature?

## What is published and what was not located

**Published.** The algebra of the rule: the matrix of shifted inputs is a Sylvester matrix, and its ranks give the minimal indices of the polynomial relations among the inputs. Statement (v) for two inputs and the classification in Section 5 of the proof are this algebra. Also published: the number of subspaces with a given dimension sequence under a shift operator (Bender, Coley, Robbins and Rumsey, 1992). The proof derives the number of good input tuples from it in a short argument (Theorem 8); in earlier versions this number was a conjecture.

**Not located.** The rule for two or more inputs as a statement about hash outputs under one seed, and the count of good inputs stated for Toeplitz matrices. Each is a short step from published results; the one-input form of the rule is in Krawczyk (1995).

## Related published work

- **One input.** Uniformity of *S·u*: Mansour, Nisan and Tiwari (1993), as attributed by Krawczyk (CRYPTO 1994). The hash of one message as its matrix of shifts applied to the seed: Krawczyk (EUROCRYPT 1995), Lemma 10 and Theorem 5. The same matrix form for the middle product: Roşca, Sakzad, Stehlé and Steinfeld (CRYPTO 2017), Lemmas 3.2 and 4.2.
- **Pairs.** Pairwise independence of *x* ↦ *Ax* + *b* for Toeplitz *A* over GF(2): Ermon, Gomes, Sabharwal and Selman, [arXiv:1309.6827](https://arxiv.org/abs/1309.6827), Proposition 2; the pair case of (iii).
- **Several inputs.** Brehm, Ishai and Resch, [arXiv:2606.07009](https://arxiv.org/abs/2606.07009), Definition 3.7, define families that send any *t* linearly independent inputs to jointly uniform outputs, and name the Toeplitz family as a classical example for *t* = 1. By (iv) it is not one for *t* = 2. Lombardi, Vaikuntanathan and Vuong (TCC 2019; ePrint 2019/1067), Lemma 10, compute the span of the shifted inputs for output lengths above the degrees of the inputs.
- **Seed reuse.** Chung and Vadhan, [arXiv:0806.1948](https://arxiv.org/abs/0806.1948), treat blocks with entropy, not fixed inputs. Extraction with a seed kept across blocks: Ma and others, [arXiv:1207.1473](https://arxiv.org/abs/1207.1473); Huang, Zhang and Ma, [arXiv:2111.14108](https://arxiv.org/abs/2111.14108); Bach, Moreno Babuglia and Brask, [arXiv:2611.03484](https://arxiv.org/abs/2611.03484). These also concern random inputs.
- **Algebra.** Minimal bases and minimal indices: Forney (1975). Ranks of Sylvester matrices: Bitmead, Kung, Anderson and Kailath (1978); Van Dooren and Dopico, [arXiv:1612.03793](https://arxiv.org/abs/1612.03793), Theorem 3.3, with genericity of full rank over the real and complex numbers in Section 5. Structure of the relations over any field (μ-bases): Hong, Hough and Kogan, [arXiv:1603.04813](https://arxiv.org/abs/1603.04813), Proposition 4. Neither of the last two concerns hashing.
- **Counting.** Subspaces by dimension sequence, for shift operators and for simple operators: Bender, Coley, Robbins and Rumsey, J. Combin. Theory Ser. A 59 (1992), Theorems 1 and 2. For every operator: Ram, Forum Math. Sigma 14 (2026), [arXiv:2309.16607](https://arxiv.org/abs/2309.16607). The same closed forms as counts of chains of subspaces: Aggarwal and Ram, [arXiv:2012.08411](https://arxiv.org/abs/2012.08411), Corollary 4.7; Chen and Tseng, [arXiv:1208.0851](https://arxiv.org/abs/1208.0851), Corollary 3.4.

The two arXiv papers on the algebra and the 1992 paper on counting were read in full. The statements cited from the three later counting papers were read in their arXiv versions, and the closed forms quoted from them were checked against enumeration. Forney (1975) and Bitmead and others (1978) could not be obtained; their results are used as restated by Van Dooren and Dopico. The hashing and cryptography papers listed here were consulted in full text in the versions cited and searched again for the rule for several inputs, which was not found in them. Mansour, Nisan and Tiwari (1993) could not be obtained.
