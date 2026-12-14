# Proofs

> **Repository copy.** This is the *Proofs* tab of the project's working document, revision 48, exported on 13 December 2026. In the text a "tab" is one of the five files of this folder: [Report](report.md), [Proofs](proofs.md), [Theorem index](theorem-index.md), [General theorems](general-theorems.md), [Referee review](referee-review.md). The Lean project that the text calls `aard_lean_project.zip` is the folder [`lean/`](../lean/); the test scripts E1 to E50 and their log belong to the folder `tests/`, and the top-level [README](../README.md) says what is in the repository. Display formulas are LaTeX; [pdf/proofs.pdf](pdf/proofs.pdf) is a typeset copy.

Each numbered result of the [Report tab](report.md) is proved here from P1, P2 and named classical facts. Notation follows the [Report tab](report.md): q is the order of the field, \[d, j\] is the Gaussian binomial coefficient, and a point is a subspace of dimension 1. "Lean" marks a machine-checked step.

## R1, kill law

The map θ ↦ (T\_θ restricted to U, taken modulo N) is linear from Θ to Hom(U, Y/N). Its kernel is the set of θ with T\_θ U ⊆ N, and its rank is ρ\_N(U). A uniform θ lies in a subspace of codimension ρ with probability q^(−ρ). Over a finite ring the same argument gives the reciprocal of the index of that subgroup (Lean: card\_eq\_ker\_mul\_image).

## R2, exact kernel law

For each θ the relative kernel K\_θ is a subspace of W. Put g(U) = Pr\[U ⊆ K\_θ\], which is q^(−ρ\_N(U)) by R1. Since g(U) is the sum of Pr\[K\_θ = U′\] over the U′ that contain U, Möbius inversion on the lattice of subspaces of W gives

```math
\Pr[K_\theta=U]=\sum_{U'\supseteq U}\mu(U,U')\,q^{-\rho_N(U')},\qquad \mu(U,U')=(-1)^{d}q^{\binom d2},\quad d=\dim U'/U .
```

Summing over the U of dimension j, each U′ of dimension d is counted \[d, j\] times. That is the stated law.

## R3, first moment and sandwich

A space of dimension δ has \[δ, 1\] = (q^δ − 1)/(q − 1) points and \[δ, 2\] lines. So the mean of \[δ, 1\] is the sum over the points of W of their kill probabilities, which is S\_1, and the mean of \[δ, 2\] is S\_2 (Lean: first\_moment\_exchange). For δ ≥ 1 we have \[δ, 1\] ≥ 1, with equality exactly when δ = 1. The truncated identity with J = 2 (Lean: q\_bonferroni) reads 1 − \[δ, 1\] + q\[δ, 2\] = q³\[δ − 1, 2\] ≥ 0. Hence \[δ, 1\] − q\[δ, 2\] ≤ 1 ≤ \[δ, 1\] whenever δ ≥ 1, and all three terms vanish at δ = 0. Taking expectations gives the sandwich and the equality criterion.

## R4, non-uniform seeds

Let C be a subspace of F\_q^n and H the set of seeds s with s·c = 0 for all c in C. For a nontrivial additive character ψ, the indicator of H is the average over c in C of ψ(s·c). For independent entries the mean of ψ(s·c) is the product over i of the mean of ψ(s\_i c\_i). If an entry is 0 with probability π₀ and otherwise uniform on the nonzero values, that mean is 1 when c\_i = 0 and π₀ − (1 − π₀)/(q − 1) = λ when c\_i ≠ 0. So Pr\[s ∈ H\] is the average of λ^wt(c) over C. The sketch kills U exactly when s annihilates C\_U, and the injectivity law follows by the inversion of R2. For any distribution μ, Pr\[s ∈ H\] is the average over C of the Fourier coefficients of μ. The coefficient at 0 is 1 and the others have modulus at most the bias ε, so the probability differs from 1/|C| by at most ε.

## R5, modulus N

The seeds that kill a subgroup U of W are those orthogonal to the submodule C\_U = Σ Z^i U under the pairing (s, x) ↦ s·x into Z/N, and that annihilator has N^n/|C\_U| elements. So Pr\[U is killed\] = 1/|C\_U|.

A homomorphism is injective on W exactly when it kills no element of prime order, that is when its kernel meets the socle of W in 0. The socle is the direct sum over the primes p of the subgroups W\[p\] of elements killed by p. Each W\[p\] is a vector space over F\_p, and every subgroup of the socle is a direct sum of subspaces U\_p of the W\[p\]. So the sketch is injective on W exactly when its kernel meets every W\[p\] in 0. The lattice of subgroups of the socle is the product of the subspace lattices of the W\[p\], and the Möbius function of a product is the product of the Möbius functions. Möbius inversion as in R2, with P2 in each factor, gives the stated sum with μ(0, U) the product of the (−1)^(r\_p) p^(r\_p(r\_p−1)/2).

## R6, strength

*Uniform law.* If ρ(U) = m·dim U for dim U ≤ ℓ, then for k ≤ ℓ every S\_d equals \[k, d\]·q^(−md), the value for a uniform m × n matrix. R2 then gives the same law, and a uniform m × k matrix has rank k with probability ∏\_{i\<k}(1 − q^(i−m)).

*Krylov families have strength exactly 1.* Strength 1 holds when every nonzero x has d\_x ≥ m. If u and Zu are independent and U = span(u, Zu), then C\_U is spanned by u, Zu, …, Z^m u and has dimension at most m + 1, which is less than 2m for m ≥ 2.

*Linearized sketches.* For independent u\_1, …, u\_d with d ≤ ℓ, the K-linear map sending (h\_0, …, h\_(ℓ−1)) to the d values Σ\_i h\_i u\_j^(q^i) is given by the Moore matrix of the u\_j, of rank d. It is onto K^d, and applying π in each coordinate is onto.

*Parameter count.* Let the strength be ℓ ≤ m and take independent functionals y\_1, …, y\_ℓ on F^m. The map from X^ℓ to the dual of Θ that sends (x\_j) to θ ↦ Σ\_j y\_j(T\_θ x\_j) is injective. Indeed, if a nonzero (x\_j) maps to 0, let (u\_i) be a basis of the span U of the x\_j and write x\_j = Σ\_i a\_ji u\_i. Then Σ\_i z\_i(T\_θ u\_i) = 0 for all θ, with z\_i = Σ\_j a\_ji y\_j not all zero. So θ ↦ T\_θ|U is not onto Hom(U, F^m), against strength ℓ. Hence dim Θ ≥ ℓ·n.

*Deficiency.* Under the trace pairing, the annihilator of the image of θ ↦ T\_θ|U consists of the maps M from Y to U with tr(M T\_θ) = 0 for all θ. For the Krylov family, M has columns c\_0, …, c\_(m−1) in U and tr(M·O\_m(Z, s)) = s·Σ Z^i c\_i.

## R7, factorization

Let s₀ be a cyclic row vector and x₀ a cyclic column vector for Z, and let R = F\[t\]/(χ). The maps h ↦ s₀h(Z) and c ↦ c(Z)x₀ are bijections from R onto the row vectors and onto the column vectors. Put λ(r) = s₀ r(Z) x₀. The i-th entry of O\_m(Z, s₀h(Z)) applied to c(Z)x₀ is s₀ h(Z) Z^i c(Z) x₀ = λ(t^i h c). The form λ(ab) is nondegenerate: if λ(ab) = 0 for all b, then s₀a(Z) vanishes on F\[Z\]x₀, which is the whole space, so s₀a(Z) = 0 and a = 0. For Z = C\_χ^T take s₀ = e\_1^T and x₀ = e\_n. Then s₀h(Z) is the coefficient vector of h and λ(r) is the coefficient of t^(n−1) in r. The elements r with λ(t^i r) = 0 for all i < m are exactly those of degree below n − m.

*A1 from R7.* The image of h ↦ hc is the ideal generated by γ = gcd(c, χ), of dimension d\_c = n − deg γ. Its elements of degree below n − m form a space of dimension max(0, d\_c − m). So ρ(c) = min(m, d\_c).

*A2(5) from P1.* The map s ↦ v of A2 is linear and onto the polynomials of degree below d, so v is uniform. By A2(4), μ\_a = h exactly when gcd(v, μ\_x) = μ\_x/h, and the number of such v is the number Φ\_q(h) of residues modulo h coprime to h.

## R8, pair count

For fixed c the map h ↦ hc has image the ideal (γ) and fibres of size q^g, where g = deg γ. The nonzero elements of (γ) of degree below n − k number q^max(0, n−k−g) − 1. Summing over c gives the formula. Each term equals q^(n−k) − q^g or 0, so it is at most q^(n−k) − 1. If a unit h fails on C, then hc lies in V∖0 for some c in C∖0, and so do the q − 1 scalar multiples of c. Hence the failing units number at most (q^k − 1)(q^(n−k) − 1)/(q − 1), which is A19(i).

*Shift.* Let χ = t^n and c = t^g·u with u a unit. As h runs over the (q − 1)q^(n−1) units, hc takes each value of valuation exactly g equally often, q^g times. The elements of valuation g and degree below n − k number (q − 1)q^(n−k−g−1) when g < n − k, and 0 otherwise. So (q − 1)q^(n−k−1) units send c into V∖0 in the first case and none in the second. Summing over c and dividing by q − 1 gives at most q^(n−1)(1 − q^(−k)) failing units, and R9 gives the same with n − k in place of k. This is A19(iii).

*Durfee number.* For unit seeds and the coordinate subspace C spanned by t^(a\_1), …, t^(a\_k), a point of valuation below n − k is killed with probability q^(−k), and a point of valuation at least n − k is never killed. If e of the exponents are at least n − k, there are (q^k − q^e)/(q − 1) killable points, so S\_1 = (1 − q^(e−k))/(q − 1) = q^−1 + … + q^−(k−e). The unit vector e\_j corresponds to t^(n−j), so k − e is the number of chosen columns j > k, which is the number of parts with λ\_i ≥ i. The kernel meets the span of the e unkillable basis elements in 0, so the corank is at most k − e. These are A27(i) and (ii), and A22 follows from R3.

## R9, duality

For a subspace A let A^⊥ be the set of x with λ(xa) = 0 for all a in A. Nondegeneracy gives dim A^⊥ = n − dim A and (A + N)^⊥ = A^⊥ ∩ N^⊥. Therefore dim(A ∩ N) = dim A + dim N − dim(A + N) = dim A + dim N − n + dim(A^⊥ ∩ N^⊥). Take A = hC. An element x lies in (hC)^⊥ exactly when λ(x h c) = 0 for all c in C, that is when xh lies in C^⊥. So (hC)^⊥ = C^⊥h^−1 (Lean: duality\_index, for any adjoint pair of automorphisms).

## R10, bijective evaluation

For c in C∖0 and v in N∖0 there is exactly one h with hc = v, and it is not 0. Counting these pairs by h gives the sum over h ≠ 0 of the number of c in C∖0 with hc in N∖0, which therefore equals (q^a − 1)(q^b − 1). When multiplication by h is linear and injective the summand is q^dim(hC ∩ N) − 1 (Lean: regular\_family\_identity).

## R12, degeneration to the shift

Let d(Z) be the dimension of the span of the maximal minors of O\_k(Z, s), as polynomials in s.

1. *Similarity.* O\_k(gZg^−1, s) = O\_k(Z, sg)·g^−1, so d depends only on the similarity class. For nonderogatory Z it depends only on χ.
2. *Scaling.* O\_k(cZ, s) = diag(1, c, …, c^(k−1))·O\_k(Z, s), so d(cZ) = d(Z) for c ≠ 0. The matrix c·C\_χ is similar to the companion matrix of χ\_c(t) = c^n χ(t/c).
3. *Specialization.* The coefficients of the minors of O\_k(C\_χ^T, s) are polynomials in the coefficients of χ, and d(χ) < r is the vanishing of all r × r minors of the coefficient matrix. Over the algebraic closure, if d(χ) < r then d(χ\_c) < r for every c ≠ 0, hence also at c = 0, where χ\_0 = t^n.
4. *The shift.* For χ = t^n, row a of O\_k is a zeros followed by s\_1, …, s\_(n−a). The minor on the columns j\_1 < … < j\_k is the determinant of the entries s\_(j\_b − a). With h\_i = s\_(i+1) it is the Jacobi–Trudi determinant of the partition with parts j\_b − b. Setting s\_1 = 1 gives the Schur functions of the partitions inside the k × (n − k) box, which are linearly independent polynomials in h\_1, h\_2, ….

So d(t^n) is the full number of minors, and by step 3 so is d(χ) for every χ. Linear independence over the algebraic closure implies it over F.

## R14, planes

For a basis w\_1, w\_2 of W the failure form is f = ℓ\_1ℓ\_4 − ℓ\_2ℓ\_3 with ℓ\_1 = s·w\_1, ℓ\_2 = s·w\_2, ℓ\_3 = s·Zw\_1, ℓ\_4 = s·Zw\_2. Let e be the dimension of the span of w\_1, w\_2, Zw\_1, Zw\_2.

- e = 4. The ℓ\_i are independent coordinates and f is the hyperbolic quadric in four variables, with q³ + q² − q zeros.
- e = 3. There is one relation among the ℓ\_i, and it reads Zu = v with u, v in W and u ≠ 0. The form f is the determinant of 2 × 2 matrices restricted to a hyperplane. The restriction is degenerate exactly when the hyperplane is tangent to the quadric, which happens exactly when v is a multiple of u, so that u is an eigenvector. Then f = (s·u)·(s·(Z − μ)w) is a product of two independent linear forms, with 2q − 1 zeros among the q² pairs of values. Otherwise f is a nondegenerate ternary form, with q² zeros among q³.
- e = 2. W is invariant and f is a binary quadratic form in the restriction of s to W. Its zeros are the functionals that vanish on the image of Z − μ on W for an eigenvalue μ. There is only 0 if the characteristic polynomial is irreducible, two lines if it has two roots, one line for a single Jordan block, and f = 0 if the restriction is scalar.

Dividing each zero count by the number of values gives the table.

## R15 and R16, conservation

The subspaces of dimension k that meet a fixed subspace of dimension n − k only in 0 number q^(k(n−k)). For a fixed matrix of rank k, apply this to its kernel; a matrix of smaller rank is injective on no subspace of dimension k. Averaging the failure indicator over W, and then over the distribution of the sketch, gives R15. The worst W fails at least as often as the average.

For flags, suppose W\_(i−1) meets the kernel K\_(i−1) of the first i − 1 rows only in 0. The step from W\_(i−1) to W\_i is a point of the quotient by W\_(i−1), a space of dimension n − i + 1. It must avoid the image of K\_i, which has dimension n − i because K\_i lies in K\_(i−1). The fraction of good points is (q^(n−i+1) − q^(n−i))/(q^(n−i+1) − 1) = (1 − 1/q)/(1 − q^(i−n−1)). The product over i ≤ r is the proportion of flags in general position, for every nested sketch of full rank.

## R18, kill events

The parameters that kill both U₁ and U₂ are those that kill U₁ + U₂. The codimension of an intersection of two subspaces is at most the sum of their codimensions (Lean: kill\_events\_correlate, in the form |H₁|·|H₂| ≤ |H₁ ∩ H₂|·|G|).

## R20, invariant summands

If the space is a direct sum of Z-invariant subspaces M₁ and M₂, a uniform seed is a pair of independent uniform functionals (s₁, s₂) on M₁ and M₂, and the sketch of a vector of M\_i depends only on s\_i. Primary components are such summands.

## R21, two-sided events and recovery

The equivalence is Lean: two\_sided\_rank. The two one-sided events depend on different seeds, so they are independent.

For the rank identity let X = R\_J and Y = L\_I with YAX invertible of size ρ. The block matrix with rows (YAX, YA) and (AX, A) is the product of the column (Y; I), the matrix A and the row (X, I). The outer factors have full column rank and full row rank, so the block matrix has the rank of A. Block elimination on the invertible corner YAX leaves the Schur complement A − AX(YAX)^−1YA = A − Â, so rank A = ρ + rank(A − Â). A uniform v lies in the kernel of A − Â with probability q^(−rank(A − Â)).

## R22, rank profile

*Flag bound.* Let F\_i be the event that O\_i kills some w in W\_i outside W\_(i−1). If i is the first index at which injectivity fails, a kernel vector of O\_i in W\_i cannot lie in W\_(i−1), because O\_i contains the rows of O\_(i−1). So the failure event is the union of the F\_i. There are q^(i−1) points of W\_i outside W\_(i−1), and strength 1 means that O\_i kills each of them with probability q^(−i). Hence Pr\[F\_i\] ≤ 1/q (Lean: flag\_union\_bound, flag\_bound\_arith).

*The case r = 2.* Let c\_1 span W\_1, let c\_1 and c\_2 span W\_2, and let p = dim Θ. The set G of parameters whose first row does not kill c\_1 has (q − 1)q^(p−1) elements. For a in F\_q let H\_a be the set of parameters with O\_2(c\_2 + a·c\_1) = 0, a subspace of codimension 2. If a ≠ b, a parameter in both H\_a and H\_b has O\_2 c\_1 = 0, so it is not in G. The sets H\_a ∩ G are therefore disjoint. Each has at most q^(p−2) − q^(p−3) elements, because H\_a meets the complement of G, a hyperplane, in codimension at most 3. So at most (q − 1)q^(p−2) elements of G fail at the second step, and at least (q − 1)²q^(p−2) parameters succeed. For the flag spanned by x and Zx with d\_x ≥ 3 the matrix is a Hankel matrix of independent uniform entries, and A9 gives equality.

*Two-sided bound.* If AR\_r has rank r, then AR\_i has rank i for every i ≤ r, the column spaces W\_i of the AR\_i form a flag, and P\_i ≠ 0 exactly when O\_i(Z, s) is injective on W\_i. For each fixed s′ the flag bound applies to s. It remains to bound the probability that AR\_r has rank below r. That happens exactly when some nonzero y in F^r satisfies s′·y(Z′)·A^T = 0, where y(Z′) = Σ y\_j Z′^j. Since deg y < r and no irreducible factor of χ′ has degree below r, y(Z′) is invertible and s′·y(Z′) is uniform. So each y is bad with probability q^(−rank A), and there are (q^r − 1)/(q − 1) choices of y up to scalars.

*The first minor.* P\_1 = s·A·s′^T. Given s, the vector sA is nonzero with probability 1 − q^(−rank A), and then P\_1 is uniform on F\_q.

## R23, simultaneous readout

By A2(4), μ\_a = μ\_x exactly when v is coprime to μ\_x. The sequence of the vector (μ\_x/p)(Z)x has generating function ((μ\_x/p)·v mod μ\_x)/μ\_x, which is zero exactly when p divides v. So μ\_a = μ\_x exactly when, for each irreducible p dividing μ\_x, the seed does not annihilate L\_(x,p). The primary components of Z for different p are invariant summands, so by R20 the events for different p are independent. For a fixed p, the seed annihilates all L\_(i,p) with i in J with probability q^(−dim Σ L\_(i,p)), and inclusion–exclusion over J gives the inner sum.

## R24, three cuts and the Hall bound

The restricted family is a tensor in Θ\* ⊗ W\* ⊗ (Y/N). Its three cut ranks are the ranks of the three matrices obtained by flattening it, so they add over direct sums, multiply over Kronecker products and do not change under field extension. A tensor with cut ranks (a, b, c) lies in a product of spaces of those dimensions, hence a ≤ bc, b ≤ ac and c ≤ ab.

*Hall bound.* Let U ≤ W and let U′ be a complement of U in W. For every θ the image of W modulo N is the sum of the images of U and of U′, so its dimension is at most σ\_N(U) + dim W − dim U. Minimizing over U gives g ≤ h over the field of the subspaces, and extending scalars gives the same bound over every extension. U = W gives h ≤ σ\_N(W) and U = 0 gives h ≤ dim W. The first step is the Lean theorem rank\_le\_hall.

*Lines.* For the line through x both ρ\_N and σ\_N equal the rank of ev\_x modulo N. So ι\_N(W) = dim W exactly when σ\_N of every line of W is at least 1.

*Alternating matrices.* The three matrices E\_ij − E\_ji are independent, no vector is killed by all of them and their images span F³, so the cut ranks are (3, 3, 3). The images of a line span a plane and those of a plane span F³, so h = 3. An alternating matrix of odd size is singular, so g = 2 over every field.

## R25, no merged invariant

Write u = (1, 1, 1), p\_a = (a, a, 1), q\_a = (a, 1, a) and r\_a = (1, a, a). These are the triples of a rank-one tensor and of the three wires of dimension a, and sums of them are triples of tensors. Let φ be additive, multiplicative and equal to 1 at u.

*Wires.* Since p\_a + p\_2 = p\_(a+1) + u, φ(p\_(a+1)) = φ(p\_a) + c\_1 with c\_1 = φ(p\_2) − 1, so φ(p\_a) = 1 + (a − 1)c\_1. Since p\_2·p\_2 = p\_4, (1 + c\_1)² = 1 + 3c\_1, so c\_1 is 0 or 1. The same holds for the slopes c\_2 of q and c\_3 of r.

*Sum of slopes.* p\_2 + q\_2 + r\_2 = 5u gives c\_1 + c\_2 + c\_3 = 2, so exactly one slope is 0.

*General triple.* For x = (a, b, c), x + (a + b + c + 3)u = p\_(a+b+1) + q\_(a+c+1) + r\_(b+c+1). Hence φ(x) = (a + b)c\_1 + (a + c)c\_2 + (b + c)c\_3 − (a + b + c), which is a, b or c according to which slope is 0. This is the Lean theorem no\_merged\_invariant.

## R26, reuse by wires and stacked seeds

*Kernel and ranks.* The stacked map sends x to (T\_θ1 x, …, T\_θd x), so its relative kernel for N^d is the intersection of the K\_θj(W, N) (Lean: stack\_ker). Its evaluation map on U is the direct sum of d copies of that of the family, so ρ becomes dρ and the output span becomes d copies, while the common kernel is unchanged. The rules for the other two wires follow in the same way.

*Law.* The d parameters are independent, so the intersection contains U with probability q^(−dρ\_N(U)). Möbius inversion (P2) gives the formula. Equivalently, apply R2 to the stacked family.

*Recoverability.* If some x ≠ 0 in W lies in every K\_θ, it lies in every intersection. Otherwise start with a member of largest rank g. While the intersection contains some x ≠ 0, add a member that does not send x into N; this lowers the dimension of the intersection. At most k − g additions are needed (Lean: recover\_by\_stacking, with the bound dim W). A stack of d members has rank at most dg, so d ≥ k/g.

*Rows against seeds.* By A1(i) the rank ρ of the line through x is min(m, d\_x), at most d\_x for every number of rows.

*Extension field.* Let α\_1, …, α\_d be a basis of F\_(q^d) over F\_q and θ′ = Σ α\_j θ\_j. For w in W, T\_θ′ w = Σ α\_j T\_θj w lies in N ⊗ F\_(q^d) exactly when every T\_θj w lies in N. So the kernel over the extension meets W in the intersection of the K\_θj, and θ′ is uniform exactly when (θ\_1, …, θ\_d) is.

## R27, conservation for pairs

A k × n sketch S of rank k is injective on U exactly when U is a complement of L = ker S. A sketch of smaller rank is injective on no subspace of dimension k. The group GL\_n is transitive on the kernels L and preserves dim(U ∩ V), so the number of ordered pairs at distance r with both members complementary to L does not depend on L.

*The count.* Fix a complement U₀ of L. The complements of L are the graphs of the linear maps A : U₀ → L, and two graphs meet in dimension k − rank(A − B). So the number of pairs with both members complementary to L is q^(k(n−k)) times the number of k × (n − k) matrices of rank r. Dividing by the number of all ordered pairs at distance r gives

```math
\frac{q^{k(n-k)}\binom{k}{r}_{\!q}\prod_{i<r}\bigl(q^{n-k}-q^{i}\bigr)}{\binom{n}{k}_{\!q}\,q^{r^{2}}\binom{k}{r}_{\!q}\binom{n-k}{r}_{\!q}}
=\bigl(1-\kappa\bigr)\frac{|GL_r(q)|}{q^{r^{2}}}=\bigl(1-\kappa\bigr)\prod_{j=1}^{r}\bigl(1-q^{-j}\bigr),
```

because the product in the numerator equals the Gaussian binomial coefficient of n − k and r times the order of GL(r, q). Averaging over the distribution of S gives the law.

*Signs.* Write φ(r) for the product of 1 − q^−j over j ≤ r, so that 1 − κ = φ(k)φ(n − k)/φ(n). If every W is preserved with probability 1 − κ, as for uniform full-rank sketches, the covariance at distance r is (1 − κ)(φ(r) − (1 − κ)). For r = k it is negative because φ(n) < φ(n − k). For r ≤ k − 1 and n ≥ 2k it is positive, because φ(r) ≥ φ(k − 1) and

```math
\prod_{j=n-k+1}^{n}\bigl(1-q^{-j}\bigr)\ \ge\ 1-\sum_{j=n-k+1}^{n}q^{-j}\ >\ 1-q^{-k}.
```

## R28, sign variation for windows

*Exterior power.* O\_k(Z, sZ^m) = O\_k(Z, s) Z^m, and by the Cauchy–Binet formula the Plücker vector of a product is the product with the compound matrix. So Δ\_W(m) = v (∧^k Z)^m p\_W, which is A29(i); its recurrence is the Cayley–Hamilton theorem for ∧^k Z. If the ξ\_I are distinct and nonzero, ∧^k Z is diagonalizable with distinct eigenvalues. The coordinate of v on the eigenvector of ξ\_I is ∏\_(i∈I) s\_i times a Vandermonde determinant of the eigenvalues in I, which is not zero for a cyclic seed. So v is a cyclic vector and the Krylov matrix of N consecutive windows is nonsingular, which is A29(ii).

*Sign rule.* Let f(m) = Σ\_(j≤N) a\_j e^(b\_j m) with b\_1 < … < b\_N, not all a\_j zero, and let V be the number of sign changes in the sequence of nonzero a\_j. If V = 0, f has no real zero. Otherwise choose β between two consecutive exponents at which the sign changes. The function e^(−βm) f(m) has the same zeros, and its derivative has the coefficients a\_j(b\_j − β), with V − 1 sign changes. By Rolle's theorem and induction on V, f has at most V real zeros counted with multiplicity.

*Application.* In the eigenbasis the sketch is a Vandermonde matrix times diag(s) times diag(λ)^m, so Δ\_W(m) = Σ\_I a\_I ξ\_I^m with a\_I equal to the Vandermonde determinant of the eigenvalues in I times ∏\_(i∈I) s\_i · \[B\_W\]\_I. For eigenvalues in increasing order the Vandermonde determinants are positive. With b\_I = log ξ\_I the sign rule bounds the real zeros of Δ\_W, and so the failing shifts, by the number of sign changes in the a\_I. This number is at most N − 1, which is A31(iii).

## R29, signs for two-row sketches

The derivation is Kareem Ibrahem's, stated for irreducible χ. It is checked here step by step and uses only that Z has no eigenvalue in F\_q. Let n ≥ 4, let E\_U be the event that O\_2(Z, s) is injective on the plane U, and write p\_U = Pr\[E\_U\], p̄ for the mean of p\_U over all planes, δ\_U = p\_U − p̄ and v for the mean of δ\_U². As in R27, φ(1) = 1 − q^−1 and φ(2) = (1 − q^−1)(1 − q^−2).

*Balance over lines.* Since Z has no eigenvalue, x and Zx are independent for every x ≠ 0, for row vectors as for column vectors. So every nonzero seed gives a sketch of rank 2, with a kernel K of dimension n − 2, and the seeds that kill a nonzero x are those orthogonal to x and Zx, equally many for every x. Fix a nonzero seed and a line L spanned by x. If x lies in K, no plane through L is preserved. Otherwise the planes through L are the points of the quotient by L, of dimension n − 1, and the preserved ones are the points outside the image of K, of dimension n − 2; there are q^(n−2) of them. Hence the sum of p\_V over the planes V through L is q^(n−2)·Pr\[x is not killed\], the same for every line. Summing over all lines counts every plane q + 1 times, so this common value is p̄ times the number of planes through a line, and the sum of δ\_V over the planes through any line is 0. The zero seed preserves no plane, so the argument covers uniform seeds and uniform nonzero seeds.

*Eigenvalues.* A plane has q + 1 lines, and two planes at distance 1 share exactly one. Summing the balance over the lines of U counts δ\_U q + 1 times and δ\_V once for each adjacent V, so the sum of δ\_V over the planes adjacent to U is −(q + 1)δ\_U (Lean: adjacent\_sum\_of\_line\_balance). The δ\_V sum to 0 over all planes, so the sum over the planes disjoint from U is −δ\_U + (q + 1)δ\_U = qδ\_U (Lean: complement\_eigen).

*Formulas.* Let d\_r be the number of planes at distance r from a given plane, and put λ\_1 = −(q + 1) and λ\_2 = q. Writing p = p̄ + δ, the mean of p\_U p\_V over the ordered pairs at distance r is p̄² + λ\_r v/d\_r (Lean: mean\_product\_of\_eigen). By R27 the mean of Pr\[E\_U and E\_V\] over the same pairs is p̄·φ(r), because p̄ = Pr\[rank 2\]·(1 − κ) by R15. Subtracting gives

```math
\overline{\operatorname{Cov}}_r=\bar p\,\bigl(\varphi(r)-\bar p\bigr)-\frac{\lambda_r}{d_r}\,v,\qquad
d_1=\frac{q(q+1)(q^{n-2}-1)}{q-1},\qquad
d_2=\frac{q^{4}(q^{n-2}-1)(q^{n-3}-1)}{(q^{2}-1)(q-1)} .
```

*Signs.* By R15, p̄ = Pr\[rank 2\]·q^(2n−4)/\[n, 2\]. For uniform seeds Pr\[rank 2\] = 1 − q^−n, and for uniform nonzero seeds it is 1, so

```math
\bar p=\frac{\varphi(2)}{1-q^{1-n}}\quad\text{(uniform seeds)},\qquad
\bar p=\frac{\varphi(2)}{(1-q^{1-n})(1-q^{-n})}\quad\text{(uniform nonzero seeds)} .
```

In both cases p̄ > φ(2). For uniform seeds p̄ < φ(1) means q^(1−n) < q^−2, that is n ≥ 4. For nonzero seeds it means 1 − q^−2 < (1 − q^(1−n))(1 − q^−n). For n ≥ 4 the right side is at least (1 − q^−3)(1 − q^−4), which exceeds 1 − q^−3 − q^−4 ≥ 1 − q^−2; for n = 3 it is smaller than 1 − q^−2. With v ≥ 0 the covariance at distance 1 is positive and at distance 2 negative (Lean: cov\_signs).

*Closed forms.* By the table of R14, for uniform seeds and Z without eigenvalue a plane U is preserved with probability φ(2), 1 − q^−1 or 1 − q^−2 according as U ∩ ZU has dimension 0, 1 or 2. For irreducible χ no plane is invariant, and the planes with U ∩ ZU ≠ 0 are the planes spanned by x and Zx, one for each point. Their proportion is f = (q² − 1)/(q^(n−1) − 1) and the two probabilities differ by (q − 1)/q³, so v = f(1 − f)(q − 1)²/q⁶. For n = 3 this gives f = 1, v = 0 and p̄ = φ(1), hence covariance 0 for uniform seeds. For nonzero seeds and n = 3, p̄ = (1 − q^−1)/(1 − q^−3) and the covariance is −q/(q² + q + 1)².

*Limits.* If Z has an eigenvector x, the line of x is killed with probability q^−1 instead of q^−2 and the balance fails. With three rows the sums of δ over the 3-spaces through a plane are not 0, and δ is not an eigenvector of any distance relation (test E31).

## R30, star law

*Count.* Let S have rank k, so that K = ker S has dimension n − k, and let T have dimension j. If T meets K outside 0, so does every U that contains T. Otherwise pass to the quotient by T, of dimension n − j, in which the image of K has dimension n − k and U/T has dimension k − j. A nonzero vector of U ∩ K maps to a nonzero vector of U/T in the image of K. Conversely, if u = κ + t with u in U, κ in K and t in T, then κ = u − t lies in U ∩ K. So U is preserved exactly when U/T is a complement of the image of K, and a subspace of dimension n − k of a space of dimension n − j has q^((k−j)(n−k)) complements. If S has rank below k, its kernel has dimension above n − k and meets every k-subspace.

*Rates.* There are \[n − j, k − j\] subspaces of dimension k through T, so the preserved fraction is q^((k−j)(n−k))/\[n − j, k − j\] = φ(k − j)φ(n − k)/φ(n − j).

*Extension.* Let T have dimension k − 1 with T ∩ K = 0, and let y lie outside T. If y = t + κ with t in T and κ in K, then κ = y − t is a nonzero vector of K in T + ⟨y⟩. Conversely, if t + ay lies in K and is not 0, then a ≠ 0 because T ∩ K = 0, so y lies in T + K (Lean: extension\_preserved\_iff; failure\_inherits for the upward rule).

*Pencil.* Let W = T + ⟨y, z⟩. The members of the pencil are U(a) = T + ⟨y + a·z⟩ for a in F\_q, and U(∞) = T + ⟨z⟩. For a vector u let Δ(u) be the determinant of the k × k matrix whose columns are the images under S of a fixed basis of T and of u. It is linear in u, so Δ(y + a·z) = Δ(y) + a·Δ(z) (Lean: det\_pencil). The member U(a) fails exactly when this vanishes, and U(∞) fails exactly when Δ(z) = 0. An affine function that is not identically 0 therefore has exactly one zero among the q + 1 members (Lean: pencil\_two\_failures, pencil\_rest\_preserved).

*Counts over pencils.* A pencil has exactly one failure exactly when one of its members is preserved. For a random pencil and a random member of it, Pr\[exactly one failure\]·q/(q + 1) = p̄.

## R31, lift law

Both members of the random pair are uniform, so each is preserved with probability p̄, and by R27 both are preserved with probability p̄φ(r). Hence Pr\[both fail\] = 1 − 2p̄ + p̄φ(r). The three formulas are the conditional probabilities and the correlation of two events with these probabilities.

*Signs.* Since p̄ ≤ 1 − κ, the correlation is positive when φ(r) > 1 − κ. For n ≥ 2k this holds for r < k by the inequality in the proof of R27, and for n < 2k it holds for r < n − k by the same inequality with k and n − k exchanged. At r = min(k, n − k) and full rank, p̄ = 1 − κ = φ(k)φ(n − k)/φ(n) exceeds φ(r).

*Meet and competition.* Let a = k − r be the dimension of the meet T = U ∩ V, a uniform a-subspace. A fixed subspace of dimension n − k is avoided by the fraction τ = q^(a(n−k))\[k, a\]/\[n, a\] of the a-subspaces, so T is preserved by a sketch of rank k with probability Pr\[rank k\]·τ. By R30 a random U through a preserved T is preserved with probability σ = φ(r)φ(n − k)/φ(n − a), and p̄ = Pr\[rank k\]·τ·σ. Therefore Pr\[both\]/p̄² = φ(r)/p̄ = (1/(Pr\[rank k\]·τ))·(φ(r)/σ), and φ(r)/σ = φ(n − k + r)/φ(n − k) is the product of 1 − q^−i for n − k < i ≤ n − k + r.

## R32, level law

*Double count.* For a function f on the k-subspaces let L\_j(f) be the sum, over the j-subspaces T, of the square of the sum of f(U) over the U that contain T. Let Y\_r(f) be the sum of f(U)f(V) over the ordered pairs at distance r. Expanding the square, a pair (U, V) is counted once for every j-subspace of U ∩ V, so

```math
L_j=\sum_{r}\binom{k-r}{j}_{\!q}\,Y_r .
```

*Inversion.* Since \[m′, j\]\[j, m\] = \[m′, m\]\[m′ − m, j − m\], and the alternating sum of q^C(i,2)·\[d, i\] over i vanishes for d ≥ 1 (Lean: q\_bonferroni with J = d), these relations invert to

```math
Y_r=\sum_{j=k-r}^{k}(-1)^{\,j-k+r}\,q^{\binom{j-k+r}{2}}\binom{j}{k-r}_{\!q}\,L_j .
```

*Levels.* For f = p the star law gives L\_j(p) = q^(2(k−j)(n−k)) times the sum of π\_j(T)² over T. By R27 the mean covariance is p̄φ(r) − Y\_r(p)/(G\_k·d\_r). Write p = p̄ + δ. The cross terms vanish because δ sums to 0, the constant p̄ contributes G\_k·d\_r·p̄², and L\_j(δ) = q^(2(k−j)(n−k))·G\_j·w\_j with w\_0 = 0. This is the formula of the [Report tab](report.md).

*Lines.* If every irreducible factor of χ has degree at least k, every nonzero vector x has d\_x ≥ k, for rows as for columns. So every nonzero seed gives rank k and every nonzero x is killed by exactly q^(n−k) seeds. Then π\_1 is constant and w\_1 = 0.

*Two seeds.* The sum of π\_j(T)² over T is G\_j times the probability that two independent sketches of rank k both preserve one uniform j-subspace. Let K and K′ be subspaces of dimension n − k whose meet has dimension n − k − d. A j-subspace T avoids both exactly when it avoids K ∩ K′ and its image in the quotient by K ∩ K′, of dimension k + d, avoids the images N and N′ of K and K′. These are d-subspaces with N ∩ N′ = 0, and q^(j(n−k−d)) subspaces T lie over each image. Möbius inversion (P2) over the pairs A ≤ N, A′ ≤ N′ counts the images, because the j-subspaces that contain A + A′ number \[k + d − a − a′, j − a − a′\]. So the fraction of j-subspaces that avoid both kernels is

```math
a_j(d)=\frac{q^{\,j(n-k-d)}}{\binom{n}{j}_{\!q}}\sum_{a,a'\ge 0}(-1)^{a+a'}\,q^{\binom a2+\binom{a'}2}\binom{d}{a}_{\!q}\binom{d}{a'}_{\!q}\binom{k+d-a-a'}{j-a-a'}_{\!q} .
```

*Irreducible χ.* Identify the space with the field of q^n elements, Z with multiplication by a root ζ of χ, and the seed s with the element σ for which s(x) = Tr(σx). The kernel of O\_k(Z, s) is the orthogonal complement of σP, where P is the span of 1, ζ, …, ζ^(k−1). For the seeds σ and ρσ the two kernels meet in the complement of σ(P + ρP). If ρ = A(ζ)/B(ζ) with coprime polynomials A and B of largest degree d < k, then P ∩ ρP has dimension k − d; for every other ρ ≠ 0 it is 0. So the kernels are at distance min(d, k). For n ≥ 2k different fractions of degree below k give different elements. By B21 the coprime pairs of monic polynomials of degree d number q^(2d) − q^(2d−1), and subtracting the first from the second shows that as many coprime pairs have A monic of degree d and deg B < d. Counting the fractions with deg A > deg B, deg B > deg A and equal degrees gives q^(2d−1)(q² − 1) elements of degree d ≥ 1, besides the q − 1 nonzero constants. With uniform seeds,

```math
\sum_T\pi_j(T)^2=G_j\,(1-q^{-n})\,q^{-n}\Bigl[(q-1)\,a_j(0)+\sum_{d=1}^{k-1}q^{2d-1}(q^2-1)\,a_j(d)+\bigl(q^{n}-q^{2k-1}\bigr)\,a_j(k)\Bigr],
```

and for nonzero seeds the right side is divided by (1 − q^−n)².

*Three rows.* Let every irreducible factor of χ have degree at least 3 and n ≥ 6, let δ = p − p̄, and for a plane T let g(T) be the sum of δ over the 3-spaces through T. Since w\_1 = 0, the inversion for δ reads

```math
Y_1=L_2-[3]\,\|\delta\|^2,\qquad Y_2=-(q+1)\,L_2+q\,[3]\,\|\delta\|^2,\qquad Y_3=q\,L_2-q^{3}\,\|\delta\|^2,
```

with L\_2 = ‖g‖², \[3\] = q² + q + 1 and ‖δ‖² = G\_3·v. The sums of g over the planes through a line vanish, because they are q + 1 times the sums of δ over the 3-spaces through that line. By the lemma of R29 the sum of g over the planes adjacent to T is −(q + 1)·g(T). Two different planes lie in a common 3-space exactly when they are adjacent, and then in one only. So summing g over the planes of the 3-spaces through T gives (\[n − 2, 1\] − q − 1)·g(T) = λ·g(T) with λ = q²·\[n − 4, 1\]. By the Cauchy–Schwarz inequality 0 ≤ L\_2 ≤ λ‖δ‖² (Lean: shadow\_energy\_le). With v ≤ p̄(1 − p̄) this gives

```math
\overline{\operatorname{Cov}}_1\ \ge\ \bar p\,\bigl[(\varphi(1)-\bar p)-c_1(1-\bar p)\bigr],\qquad
\overline{\operatorname{Cov}}_2\ \ge\ \bar p\,\bigl[(\varphi(2)-\bar p)-c_2(1-\bar p)\bigr],\qquad
\overline{\operatorname{Cov}}_3\ \le\ -\bar p\,\bigl[(\bar p-\varphi(3))-c_3(1-\bar p)\bigr],
```

```math
c_1=\frac{\lambda-[3]}{d_1}<\frac{1}{q^{2}+q+1},\qquad
c_2=\frac{q\,[3]}{d_2}=\frac{1}{q^{3}\binom{n-3}{2}_{\!q}},\qquad
c_3=\frac{q^{3}}{d_3}=\frac{1}{q^{6}\binom{n-3}{3}_{\!q}} .
```

The step from the brackets to the signs is Lean: cov\_sign\_pos, cov\_sign\_neg. It remains to show that the three brackets are positive. Put a = 1/q. For uniform seeds p̄ = φ(3)/((1 − a^(n−2))(1 − a^(n−1))) decreases in n, so φ(3) < p̄ ≤ φ(3)/((1 − a⁴)(1 − a⁵)) and 1 − p̄ < a + a².

- **Distance 1.** The bracket decreases in p̄. At the largest p̄, φ(1) − p̄ ≥ (1 − a)(a² + a³ − a⁵ − a⁷)/(1 + a²), which is at least 0.475·a², while c\_1(1 − p̄) < a³(1 + a)/(1 + a + a²) ≤ 0.429·a².
- **Distance 2.** For n ≥ 7, φ(2) − p̄ ≥ φ(2)·a³(1 − a² − a³) ≥ (15/64)·a³ and c\_2(1 − p̄) < a⁷. For n = 6, φ(2) − p̄ ≥ φ(2)·a³(1 − a − a²) and c\_2(1 − p̄) < a⁶, which settles q ≥ 3; for q = 2 the two sides are 17/1240 and 99/8680.
- **Distance 3.** Here p̄ − φ(3) > φ(3)·a^(n−2) and c\_3(1 − p̄) < a^(3n−12), and φ(3) ≥ 21/64 > a^(2n−10).

For nonzero seeds p̄ is divided by 1 − a^n and the same comparisons hold with slightly different constants. The one exception is distance 2 with q = 2 and n = 6, where the two sides are 89/11160 and 883/78120; there all 14 similarity classes were enumerated (test E34).

## R33, risk map

*Generic.* If D\_k(U) = k², the k² vectors obtained from a basis of U by the powers of Z below k are independent. The entries of the sketch on U are then independent and uniform, and a uniform k × k matrix is invertible with probability φ(k).

*Krylov subspace.* On the basis x, Zx, …, Z^(k−1)x the sketch has the entry a(i + j) in row i and column j, where a(m) = s·Z^m x. This is a Hankel matrix. If d\_x ≥ 2k − 1, the a(m) with m ≤ 2k − 2 are independent and uniform (B26), and a uniform Hankel matrix is nonsingular with probability 1 − 1/q (Daykin 1960; García-Armas, Ghorpade and Ram 2011).

*Invariant subspace.* The sketch on U depends only on the restriction λ of s to U, which is uniform on the dual of U. It is injective exactly when λ, λZ, …, λZ^(k−1) span the dual, that is when λ is a cyclic vector for the transpose of Z on U. That map is cyclic with minimal polynomial μ, so its cyclic vectors correspond to the units of F\_q\[t\]/(μ). Their proportion is the product of 1 − q^(−deg p) over the irreducible p dividing μ.

*Shares.* For a uniform U the outcome has mean p̄ and variance p̄(1 − p̄), which is the mean of p\_U(1 − p\_U) plus v. So position explains the share v/(p̄(1 − p̄)), and one neighbour at distance r explains the square of the correlation of R31.

## R34, the kernel law from the preservation probabilities

The statement and the four steps of the proof are Kareem Ibrahem's. The product form of the coefficients, the consequences and the checks are added here. Write ν(K) = Pr\[ker S = K and rank S = k\] for a subspace K of dimension n − k.

*Setting.* A matrix S of rank k is injective on U exactly when U meets its kernel only in 0, and a matrix of smaller rank is injective on no k-subspace. So p\_U is the sum of ν(K) over the K with U ∩ K = 0.

*Step 1, star law.* For T of dimension j ≤ k let π(T) = Pr\[T ∩ ker S = 0 and rank S = k\]. By R30, π(T) is q^(−(k−j)(n−k)) times the sum of p\_U over the k-subspaces U that contain T.

*Step 2, Möbius inversion.* Let m(L) = Pr\[L ⊆ ker S and rank S = k\]. For a fixed S of rank k with kernel K, the indicator of T ∩ K = 0 is the sum of μ(0, L) over the subspaces L of T ∩ K (P2). Taking expectations, π(T) is the sum of μ(0, L)·m(L) over the subspaces L of T. The subspaces of dimension at most k form a lower set, so this relation inverts on them:

```math
m(T)=\frac{1}{\mu(0,T)}\sum_{L\le T}\mu(L,T)\,\pi(L),\qquad \mu(L,T)=(-1)^{d}q^{\binom d2},\quad d=\dim T-\dim L .
```

*Step 3, n ≤ 2k.* Take T = K of dimension n − k ≤ k. If K lies in the kernel of a matrix of rank k, it is the kernel, so m(K) = ν(K).

*Step 4, n > 2k.* For U of dimension k and K of dimension n − k, U ∩ K = 0 exactly when U + K is the whole space, that is when the orthogonal complements of U and K meet only in 0. These have dimensions n − k and k, and the complement of K is the row space of S. The count behind R30 concerns a pair of subspaces of complementary dimensions and nothing else, so steps 1 to 3 apply to the complements, with n − k in the place of k, and give Pr\[the row space is the complement of K and rank k\] = ν(K).

*Closed form.* Substitute step 1 into step 2 for T = K and collect the coefficient of p\_U. It is a sum over the subspaces L of U ∩ K, and with i = dim(U ∩ K) it equals

```math
q^{-k(n-k)}\sum_{j=0}^{i}(-1)^{j}\,q^{\binom{j+1}{2}}\binom{i}{j}_{\!q}=q^{-k(n-k)}\prod_{l=1}^{i}\bigl(1-q^{\,l}\bigr)
```

by the q-binomial theorem (Lean: q\_binomial, inverse\_coefficient). The exponent comes from C(n−k−j, 2) − C(n−k, 2) − (k−j)(n−k) = C(j+1, 2) − k(n−k). The coefficient depends only on dim(U ∩ K), which is also the dimension of the meet of the orthogonal complements, so the same formula holds for n > 2k.

*Rank deficiency.* Step 1 with T = 0 gives Pr\[rank S = k\] = q^(−k(n−k)) times the sum of all p\_U, which is R15.

*Joint law.* The vector of outcomes on all k-subspaces is the zero vector when rank S < k and the indicator of the complements of ker S otherwise. Its law is fixed by ν and Pr\[rank S < k\], hence by the p\_U.

*Realizable maps.* Let p be a function on the k-subspaces for which the formula gives ν ≥ 0 with total mass at most 1. The total mass is q^(−k(n−k)) times the sum of the p\_U, because every subspace of dimension n − k has q^(k(n−k)) complements. Take a fixed matrix with kernel K with probability ν(K) and the zero matrix with the remaining probability. Its preservation map is p, because the formula inverts the relation of the setting. For a constant map p = c the mass is c/(1 − κ).

*Spectrum and stability.* Let M be the matrix of the setting, with entry 1 at (U, K) when U ∩ K = 0, and Mᵀ its transpose. The minimal polynomial of MᵀM is the product of x − q^(2k(n−k) − j(n+1−j)) over 0 ≤ j ≤ min(k, n−k). This is classical (Sources of the Report) and is not proved here; E36 checks it in exact integers for 33 triples (q, n, k). So every singular value of M is at least q^(e(E−1)/2), the value at j = e, with e = min(k, n−k) and E = max(k, n−k). For two maps p and p′ with kernel laws ν and ν′, the difference ν − ν′ is the inverse of M applied to p − p′, so its Euclidean norm is at most q^(−e(E−1)/2) times that of p − p′.

## R35, failing shifts for integer data

Z and s have integer entries, B\_W is an integer basis matrix of W and u\_m = Δ\_W(m). By A29(i), which is R28, u satisfies the recurrence whose coefficients are those of the characteristic polynomial of ∧^k Z. They are integers and the leading one is 1, so u is an integer linear recurrence of order N.

*Hypothesis S.* The hypothesis, item C0 of the AARD known values, is taken as valid. It gives computable θ = θ(N, M) and ψ = ψ(N) with two properties. (1) If u has a zero, it has one at an index at most θ. (2) For m, m′ > θ with m ≡ m′ modulo ψ, the term u\_m is 0 exactly when u\_m′ is 0.

*A32(a) and the certificate.* By (2) a shift m > θ fails exactly when the shift of (θ, θ + ψ\] in its class modulo ψ fails. So E(W) is the set of failing shifts up to θ together with the classes of the failing shifts in (θ, θ + ψ\], and it is computed from the windows at shifts 0 to θ + ψ. By (1) it is empty exactly when no shift up to θ fails.

*A32(b).* Let Z be invertible and the seed cyclic, and let no quotient of two of the N products ξ\_I be a root of unity. Suppose a shift m₀ > θ fails. By (2) so does m₀ + jψ for every j ≥ 0. The products ξ\_I are distinct and nonzero, so u\_m = Σ\_I a\_I ξ\_I^m, and the numbers ξ\_I^ψ are distinct because no quotient of two products is a root of unity. The equations Σ\_I a\_I ξ\_I^(m₀) (ξ\_I^ψ)^j = 0 for 0 ≤ j < N form a Vandermonde system, so every a\_I is 0 and u vanishes identically. This contradicts A29(ii): for a cyclic seed no subspace fails N consecutive windows.

*A32(c).* The sequence u is an integer linear recurrence, so an algorithm for the Skolem problem decides whether a window fails. Conversely every integer linear recurrence is s Z^m x for a companion matrix Z, the case k = 1.

*Several subspaces.* The shifts at which the window preserves every W\_j are the complement of the union of the E(W\_j). Beyond the largest of the bounds θ this set is a union of classes modulo the least common multiple L of the ψ(N\_j). So it is nonempty exactly when it contains a shift up to that bound plus L.

*One prime.* Let χ be primitive modulo p and s not zero modulo p, let 1 ≤ k ≤ n − 1, and let E(W) contain a + jd for every j ≥ 0. The d(p^n − 1) shifts from a on contain the p^n − 1 terms a + jd with j < p^n − 1. They split into d runs of p^n − 1 consecutive shifts, each with at most F failing shifts by A30(iii). So p^n − 1 ≤ dF. Since (p^k − 1)(p^(n−k) − 1) < p^n − 1, the quotient (p^n − 1)/F exceeds p − 1. A class that fails beyond θ is such a progression with d = ψ, so there is none when ψ < p.

*Real spectrum.* Let Z be invertible with real eigenvalues. Then u\_m = Σ\_i P\_i(m) ξ\_i^m for all m ≥ 0, with distinct nonzero real ξ\_i and real polynomials P\_i whose weights deg P\_i + 1 add up to at most N. For m = 2j + r write ξ\_i^m = ξ\_i^r (ξ\_i²)^j and collect the terms with equal square η = ξ\_i². This gives u\_(2j+r) = Σ\_η Q\_η(j) η^j with distinct positive η and total weight at most N.

*Rule of signs.* Let f(x) = Σ\_t Q\_t(x) e^(λ\_t x) with distinct real λ\_t and real polynomials Q\_t, not all zero, of total weight w. Then f has at most w − 1 real zeros. For w = 1 it has none. For w ≥ 2 take an index t with Q\_t ≠ 0. The derivative of e^(−λ\_t x) f(x) has the same form with weight w − 1, and it is not identically zero because the functions x^a e^(μx) are linearly independent. Rolle's theorem gives the step. With λ = log η, a parity class in which some Q\_η is not zero has at most N − 1 failing shifts, and a class in which all are zero fails entirely.

## R36, the cost of recovery by stacking

The collection is a finite set of linear maps T on X with costs c(T) > 0, W has dimension k and K\_T = W ∩ ker T. For a set S of members, K\_S is the intersection of the K\_T with T in S, and f(S) = k − dim K\_S. The set S recovers W when K\_S = 0. The definitions of d\* and C\* are Kareem Ibrahem's. Everything below holds for relative kernels K\_T(W, N) as well.

*Sets of at most k members.* A sequence recovers W exactly when its set of members does, and a repeated member changes nothing. Take a recovering set of least cost and list its members in any order. A member that does not lower the dimension of the running intersection can be dropped, and the set still recovers W at no higher cost. After the drops each member lowers the dimension by at least 1, so at most k remain (Lean: recover\_by\_stacking). Recovering sets exist exactly when the kernels of all members meet W only in 0, that is when ι(W) = k.

*Polymatroid.* The annihilator in the dual of W of an intersection of kernels is the sum of the row spaces, so f(S) is the dimension of the sum of the row spaces of the members of S on W. It is monotone. For kernels B ≤ A and a further kernel L, dim A − dim(A ∩ L) = dim(A + L) − dim L ≥ dim(B + L) − dim L = dim B − dim(B ∩ L) (Lean: stack\_gain\_antitone). So the gain of a member can only fall as the set grows, which is submodularity.

*Price bound.* Let S recover W and let U ≤ W be nonzero. The map that sends u to the values Tu, T in S, is injective on U, so dim U is at most the sum of the ranks rank(T|U). Let π be the least value of c(T)/rank(T|U) over the members of positive rank on U. Then c(T) ≥ π·rank(T|U) for every member, and c(S) ≥ π·dim U (Lean: price\_bound).

*Rank one.* If every member has rank at most 1 on W, the members of rank 1 are vectors of the dual of W and a recovering set is a spanning set. A cheapest one is a basis. The greedy choice takes the cheapest vector outside the span so far, which finds a cheapest basis of a matroid.

*Rank two.* Let every member have rank at most 2 on W. Call a set of members of rank 2 a matching when f equals twice its size, and let ν be the largest size of a matching. Extend a largest matching by members that each raise f. At most k − 2ν are needed, so d\* ≤ k − ν. Conversely list a recovering set of d\* members in any order. Each raises f by 1 or 2, since a member that raised it by 0 could be dropped. If a of them raise it by 2 and b by 1, then 2a + b = k and a + b = d\*, so a = k − d\*. These a members form a matching: a member that adds 2 to the span of all earlier members adds 2 to the span of the earlier ones among the a. So ν ≥ k − d\*.

*Rank three.* Let W = X = F^k and, for a triple e of coordinates, let T\_e keep the three coordinates in e. A set of such members recovers W exactly when its triples cover all coordinates. So d\* ≤ k/3 exactly when the triples contain an exact cover.

*Priced by class.* Stack d\_j independent uniform members of family j, for each j. The stack is a uniform member of a linear family whose parameter space is the product of the parameter spaces. Its evaluation map on U is the direct sum of the evaluation maps, of rank Σ\_j d\_j ρ\_j(U). By R2 the stack has no kernel on W with probability P\_d(W). The recovering stacks of shape d are that fraction of all stacks of shape d, so the shape is feasible exactly when P\_d(W) > 0.

*Random stacking.* For one family let D be the first length at which a sequence of independent uniform members recovers W. Then Pr\[D > d\] = 1 − P\_d(W), which is minus the sum over U ≠ 0 of (−1)^(dim U) q^C(dim U, 2) q^(−dρ(U)). Without a common kernel ρ(U) ≥ 1 for U ≠ 0. Summing the geometric series over d ≥ 0 gives the formula for E\[D\].

*Whole space.* Let W = X and let every member be a Krylov sketch with n rows. By the Cayley–Hamilton theorem the rows of a stack with seeds s\_1, …, s\_d span the submodule of row vectors generated by the seeds under s ↦ sZ. The stack is injective exactly when this submodule is everything. A finitely generated torsion module over F\[t\] needs as many generators as it has invariant factors: reduce modulo an irreducible factor p of the smallest invariant factor and count dimensions over F\[t\]/(p).

## R37, the kernel law for every rank

**Setting.** S is a random k × n matrix over F\_q with k ≤ n, and K = ker S, so dim K ≥ n − k. For a subspace L let π(L) = Pr\[L ∩ K = 0\]. Then π(L) = p\_j(L) for dim L = j ≤ k, and π(L) = 0 for dim L > k, because dim L + dim K > n forces a common nonzero vector. Let ν(K₀) = Pr\[K = K₀\] and m(T) = Pr\[T ⊆ K\].

**The procedure.** L ∩ K = 0 forces dim L ≤ rank S. So for dim L = j

```math
p_j(L)=\sum_{r=j}^{k}\ \sum_{\dim K_0=n-r}\bigl[L\cap K_0=0\bigr]\ \nu(K_0).
```

Suppose ν is known on the ranks above r. Subtracting their terms from p\_r leaves, for dim U = r, the remainder t\_r(U) = Σ \[U ∩ K₀ = 0\] ν(K₀) over dim K₀ = n − r, which is Pr\[U preserved and rank S = r\]. The matrix of this system is the one inverted in R34, with r in place of k. So ν(K₀) = q^(−r(n−r)) Σ\_U Π\_(1 ≤ l ≤ dim(U ∩ K₀)) (1 − q^l) t\_r(U) for dim K₀ = n − r. At r = k nothing is subtracted, and induction downward gives every rank; at r = 0 the remainder is Pr\[S = 0\].

**Closed form.** The sum of μ(0,T) over the subspaces T of X is 1 for X = 0 and 0 otherwise. Taking X = L ∩ K and expectations gives π(L) = Σ\_(T ⊆ L) μ(0,T) m(T) for every L. Möbius inversion below T gives μ(0,T) m(T) = Σ\_(L ⊆ T) μ(L,T) π(L), and Möbius inversion above K₀ gives ν(K₀) = Σ\_(T ⊇ K₀) μ(K₀,T) m(T). Hence

```math
\nu(K_0)=\sum_{L}\pi(L)\sum_{T\supseteq K_0+L}\frac{\mu(K_0,T)\,\mu(L,T)}{\mu(0,T)} .
```

Let a = dim K₀, b = dim L, i = dim(K₀ ∩ L) and m = n − dim(K₀ + L) = n − a − b + i. The subspaces T ⊇ K₀ + L of dimension dim(K₀ + L) + u number \[m, u\], and μ(X,T) = (−1)^d q^C(d,2) with d = dim T − dim X. The signs multiply to (−1)^(i+u) and the exponents add to C(i+1,2) − ab + C(u,2) − iu. So the inner sum is

```math
(-1)^{i}q^{\binom{i+1}{2}-ab}\sum_{u=0}^{m}(-1)^{u}q^{\binom{u}{2}}q^{-iu}\binom{m}{u}_{\!q}=(-1)^{i}q^{\binom{i+1}{2}-ab}\prod_{l=0}^{m-1}\bigl(1-q^{\,l-i}\bigr)
```

by the q-binomial theorem. For i < m the factor with l = i is 0, so subspaces with a + b < n do not enter. For i ≥ m the product equals q^(C(m,2) − im) times the product of q^e − 1 over i − m + 1 ≤ e ≤ i. With a = n − r and b = j one has m = r − j + i and C(i+1,2) + C(m,2) − im = C(j−r+1,2), which is the coefficient of the closed form. The sum stops at j = k because π(L) = 0 for dim L > k. In Lean, q\_binomial\_hom, full\_inverse\_coefficient and full\_inverse\_coefficient\_zero are the sum over u with denominators cleared.

**Classical part.** The first identity writes the matrix \[L ∩ K = 0\] over all pairs of subspaces as ζᵀ D ζ, with ζ the incidence of T ⊆ L and D the diagonal matrix of the μ(0,T). This is the factorization of Lindström and Wilf for meet matrices, and it gives the invertibility for k = n at once. The restriction to dim L ≤ k and dim K₀ ≥ n − k and the closed form are derived above.

**Stars.** Fix ρ ≤ k and T with dim T = j ≤ ρ. A matrix of rank ρ with kernel K₀ is injective on exactly q^((ρ−j)(n−ρ)) of the ρ-subspaces U ⊇ T if T ∩ K₀ = 0, and on none of them otherwise. This is R30 for a matrix with ρ independent rows and the same kernel. Taking expectations over the sketches of rank ρ gives Pr\[T preserved and rank S = ρ\] = q^(−(ρ−j)(n−ρ)) Σ t\_ρ(U), the sum over the ρ-subspaces U ⊇ T.

This is the term that rank ρ contributes to p\_j(T), so the subtraction needs only the remainders t\_ρ. Since t\_k = p\_k, the difference p\_j(T) − q^(−(k−j)(n−k)) Σ\_(U ⊇ T) p\_k(U) is Pr\[T preserved and rank S < k\].

**Rank law.** A subspace K₀ of dimension n − ρ meets exactly q^(j(n−ρ)) \[ρ, j\] subspaces of dimension j trivially: choose the image in the quotient by K₀, then one of q^(j(n−ρ)) lifts. With R\_ρ = Pr\[rank S = ρ\] this gives P\_j = Σ\_ρ q^(j(n−ρ)) \[ρ, j\] R\_ρ. In base x = 1/q, where \[ρ, j\] in base q equals q^(j(ρ−j)) times \[ρ, j\] in base x, it reads q^(−j(n−j)) P\_j = Σ\_ρ \[ρ, j\] R\_ρ.

In any base, \[ρ, j\]\[j, r\] = \[ρ, r\]\[ρ−r, j−r\], and the sum of (−1)^u x^C(u,2) \[m, u\] over u is 0 for m ≥ 1 by the q-binomial theorem. So the sum over j of (−1)^(j−r) x^C(j−r,2) \[j, r\] \[ρ, j\] is 1 for ρ = r and 0 otherwise, and R\_r = Σ\_j (−1)^(j−r) x^C(j−r,2) \[j, r\] q^(−j(n−j)) P\_j in base x. Returning to base q with \[j, r\] in base x equal to q^(−r(j−r)) \[j, r\] gives the stated formula.

**Stacks.** Let S₁ and S₂ be independent and S the one stacked on the other. Then ker S = ker S₁ ∩ ker S₂ and Pr\[T ⊆ ker S\] = m₁(T) m₂(T). The first identity of the closed-form argument, applied to S, gives π(L) = Σ\_(T ⊆ L) μ(0,T) m₁(T) m₂(T), and the second computes each factor from the preservation probabilities of its sketch. For d independent copies π\_d(W) = Σ\_(T ⊆ W) μ(0,T) m(T)^d. A uniform member of a linear family has m(T) = q^(−ρ(T)), which is R26.

As d grows, π\_d(W) tends to the sum of μ(0,T) over the T ⊆ W with m(T) = 1. These are the subspaces of W ∩ K\*, where K\* is the intersection of the kernels of positive probability. So the limit is 1 if W ∩ K\* = 0 and 0 otherwise, and W ∩ K\* = 0 means that every line of W is preserved with positive probability. In that case m(T) < 1 for every T ≠ 0 in W, and the number D of copies needed has E\[D\] = Σ\_(d ≥ 0) (1 − π\_d(W)), which is the sum of (−1)^(dim T − 1) q^C(dim T, 2) / (1 − m(T)) over the T ≠ 0 in W.

**Stability.** Write c(K₀, L) for the entries of the inverse C. For a vector x, the Cauchy–Schwarz inequality gives (Σ\_L c(K₀,L) x\_L)² ≤ (Σ\_L |c(K₀,L)|)(Σ\_L |c(K₀,L)| x\_L²). Summing over K₀ gives |Cx|² ≤ R·Γ·|x|², where R and Γ are the largest absolute row and column sums. So A = (R·Γ)^(1/2) bounds the amplification.

For dim K₀ = n − r there are q^((j−i)(n−r−i)) \[n−r, i\] \[r, j−i\] subspaces L of dimension j with dim(K₀ ∩ L) = i. For dim L = j there are q^((n−r−i)(j−i)) \[j, i\] \[n−j, n−r−i\] subspaces K₀ of dimension n − r with dim(K₀ ∩ L) = i. With the closed form, R and Γ are finite sums over (j, i) and over (r, i).

For a bound free of n and k, use \[a, b\] ≤ q^(b(a−b))/φ(q) with φ(q) the product of 1 − q^(−e) over e ≥ 1, and bound the product of q^e − 1 over j − r + 1 ≤ e ≤ i by q^(C(i+1,2) − C(j−r+1,2)). Put d = j − r and s = i − d. A term of a row sum is then at most φ(q)^(−2) q^E with E = −C(i,2) − d(j − i) = −C(d,2) − C(s,2) − dr. A term of a column sum is at most φ(q)^(−2) q^E with E = −C(i,2) − d(n − r − i) = −C(d,2) − C(s,2) − d(n − j). Summing over d, s ≥ 0 gives R, Γ ≤ θ(q)²/φ(q)², where θ(q) is the sum of q^(−C(i,2)) over i ≥ 0. Hence A ≤ θ(q)²/φ(q)², which is 83.7 for q = 2 and decreases to 4 as q grows.

## R38, relative kernels and shifted injectivity

**Setting.** M is the space of m × n matrices over F\_q, acting as maps F^n → F^m, and ν(B) = Pr\[T = B\]. Put ⟨C, B⟩ = Σ c\_ij b\_ij, fix a nontrivial additive character χ of F\_q, and let ĝ(C) = Σ\_B g(B) χ(⟨C, B⟩). Orthogonality: for a subspace V of M, the sum of χ(⟨C, B⟩) over B in V is |V| if C lies in the annihilator V^⊥ and 0 otherwise.

**The counterexample.** Let q = 2 and m = n = 2, and let T be invertible. Then T(U) ⊆ N holds when U = 0, when N is the whole space, or when U and N are lines with T(U) = N, and in no other case. So the family consists of the probabilities Pr\[σ(i) = j\] for the permutation σ that T induces on the three nonzero vectors. Each of them is 1/3 for the uniform law on the three even permutations and for the uniform law on the three odd ones. For X ⊆ W, Pr\[T⁻¹(N) ∩ W ⊇ X\] = Pr\[T(X) ⊆ N\], so the law of each relative kernel is a Möbius transform of the family.

**Extent.** The matrices B with B(U) ⊆ N form the subspace V annihilated by the y xᵀ with y in N^⊥ and x in U. So V^⊥ consists of the C with column space in N^⊥ and row space in U, and |V^⊥| = q^(dim U · codim N). By orthogonality the indicator of V is the average of χ(⟨C, B⟩) over C in V^⊥, hence

```math
\Pr[T(U)\subseteq N]=q^{-\dim U\cdot\operatorname{codim}N}\sum_{\operatorname{col}C\subseteq N^{\perp},\ \operatorname{row}C\subseteq U}\widehat\nu(C).
```

Möbius inversion in both subspaces turns these sums into s(P, U), the sum of ν̂(C) over the C with column space P and row space U, and back. The classes are disjoint and nonempty for dim P = dim U, so the functionals s(P, U) are independent and their number is Σ\_r \[m, r\]\[n, r\]. A class of rank r has |GL\_r(q)| elements, C = Y G Xᵀ with fixed bases Y of P and X of U. So the family determines ν exactly when every class is one matrix: when min(m, n) = 0, or q = 2 and min(m, n) = 1. For a fixed matrix B the family gives the line spanned by Bx for every x; two matrices with the same lines and the same kernel are proportional.

**Shifts.** f is even, so p(A) = Σ\_B ν(B) f(A − B) = (ν ∗ f)(A) and p̂ = ν̂·f̂. The map ν ↦ p is diagonal in the basis of characters, with entries f̂(C), and is injective exactly when no f̂(C) is 0. By Möbius inversion f(B) is the sum of μ(0, U) over the U ⊆ ker B. The B with U ⊆ ker B form a subspace of dimension m(n − dim U) whose annihilator is the set of C with row space in U. Orthogonality gives f̂(C) = Σ μ(0, U) q^(m(n − dim U)) over the U that contain the row space of C, and \[n−r, d−r\] of them have dimension d. This is the sum of R38.

With u = d − r and C(r+u, 2) = C(r, 2) + ru + C(u, 2) the sum becomes

```math
\widehat f(C)=(-1)^{r}q^{\binom r2}\sum_{u=0}^{n-r}(-1)^{u}q^{\binom u2}\,(q^{r})^{u}\,(q^{m})^{\,n-r-u}\binom{n-r}{u}_{\!q}=(-1)^{r}q^{\binom r2}\prod_{l=0}^{n-r-1}\bigl(q^{m}-q^{\,r+l}\bigr)
```

by the homogeneous q-binomial theorem (Lean: q\_binomial\_hom). Each factor is q^(r+l)(q^(m−r−l) − 1), and C(r, 2) plus the sum of the r + l is C(n, 2). The exponents m − r − l run from m − n + 1 to m − r and are at least 1 because m ≥ n. Lean: shift\_transform and shift\_transform\_ne\_zero.

**Inverse kernel.** Let c(r) = 1/f̂ at rank r, and let g have transform 1/f̂, so that g ∗ f is the unit mass at 0 and ν = g ∗ p. Write c(r) = Σ\_(d ≥ r) β\_d \[n−r, d−r\], that is c(C) = Σ\_U β\_(dim U) \[row C ⊆ U\]. The inverse transform of \[row C ⊆ U\] is q^(m dim U − mn) \[U ⊆ ker X\], so g(X) = q^(−mn) Σ\_d β\_d q^(md) \[n−s, d\] for rank X = s.

Gauss inversion, as in the rank law of R37, gives β\_d = Σ\_(r ≥ d) (−1)^(r−d) q^C(r−d, 2) \[n−d, n−r\] c(r). With e = n − d and t = n − r the signs combine to (−1)^d, and β\_d = (−1)^d q^(−C(n,2)) Σ\_(t ≤ e) q^C(e−t, 2) \[e, t\] / Π\_(m−n < j ≤ m−n+t) (q^j − 1). Multiplied by Π\_(m−n < j ≤ m−d) (q^j − 1), the term t counts the (m − d) × e matrices with a kernel of dimension t. All terms together count all q^(e(m−d)) matrices. So β\_d = (−1)^d q^((n−d)(m−d) − C(n,2)) / Π\_(m−n < j ≤ m−d) (q^j − 1), and −mn + (n−d)(m−d) + md = −d(n−d) gives the formula for g.

**Number of shifts and stability.** For every B the sum of f(A − B) over A is the number of full-rank matrices, so the p(A) add up to it. The characters, scaled by q^(−mn/2), are an orthonormal basis in which ν ↦ p is diagonal. So its singular values are the |f̂(C)|, and the least, at rank n, is q^C(n,2).

**Every rank level.** Let e\_k be the indicator of rank k, for any m and n. By Möbius inversion above the kernel, \[ker B = K\] is the sum of μ(K, U) \[U ⊆ ker B\] over U ⊇ K. Summing over the K of dimension n − k and transforming as before, with j = n − dim U,

```math
\widehat e_k(C)=\sum_{j=0}^{k}(-1)^{k-j}q^{\,mj+\binom{k-j}{2}}\binom{n-j}{n-k}_{\!q}\binom{n-r}{j}_{\!q}.
```

The exponent of the term j + 1 exceeds that of the term j by m − (k − j − 1) ≥ 1, because k ≤ m. Gaussian binomials are congruent to 1 modulo q, and the term j = 0 is (−1)^k q^C(k,2) \[n, k\]. So ê\_k(C) is q^C(k,2) times an integer congruent to (−1)^k modulo q, and is not 0. Lean: level\_transform\_valuation and level\_transform\_ne\_zero.

**Rank events.** For a set S of ranks, ê\_S is the sum of the ê\_k with k in S. The powers C(k, 2) are distinct for k ≥ 1, and C(0, 2) = C(1, 2) = 0. If S does not contain both 0 and 1, one term carries the least power of q alone, so ê\_S(C) ≠ 0 for every C. If S contains 0 and 1 and is not the set of all ranks, its complement S′ is of the first kind. Then ê\_S(C) = −ê\_S′(C) ≠ 0 for C ≠ 0, and ê\_S(0) is the number of matrices with rank in S, which is positive. So convolution with e\_S is invertible.

**Graphs.** The graph of B is the set of (x, Bx) in F^n ⊕ F^m. A common point of the graphs of T and A is an x with (T − A)x = 0, and a point of the graph of T in W ⊕ N is an x in W with Tx in N. The graphs are the n-subspaces that meet 0 ⊕ F^m only in 0, and there are q^(mn) of them. The graph of T is the kernel of the sketch (T | −I) with m rows on F^(n+m), so p(A) is the preservation probability of the graph of A in the sense of R34 and R37.

**Seeds.** For a linear family put G\_W = {θ : T\_θ injective on W}. Then Pr\[T\_(θ−a) injective on W\] is the convolution on the seed space of the law of θ with the indicator of G\_W. If θ ↦ T\_θ on W is a bijection onto all maps from W to the output space, it carries this to the convolution of R38, which is invertible. If a nonzero seed κ kills W, the probabilities are the same for the seeds θ and θ + κ, so point masses at these two seeds are not separated.

## R39, one orbit of test subspaces

**Kernels.** Let Tr be the trace of F over F\_q. Every linear functional on F is x ↦ Tr(θx) for one θ, and Z is multiplication by α. The Krylov sketch of the seed Tr(θ·) has the rows x ↦ Tr(θα^i x) for i < k, so its kernel is the set of x with Tr(θux) = 0 for all u in U₀. The products uκ with u in U₀ and κ in K₀ are polynomials in α of degree at most n − 2. They lie in the hyperplane H = span(1, …, α^(n−2)), and H is the kernel of x ↦ Tr(cx) for some c ≠ 0. So Tr(c·uκ) = 0 for all u and κ, the space cK₀ is orthogonal to U₀, and by its dimension n − k it is the whole orthogonal complement. The kernel of the sketch is therefore θ⁻¹cK₀. The seeds θ and θ′ give the same kernel exactly when θ′/θ stabilizes K₀.

**Orbit size.** Let cK₀ = K₀ with c outside F\_q. Then c = c·1 lies in K₀, so c is a polynomial in α of some degree s with 1 ≤ s ≤ n − k − 1. But α^(n−k−s) lies in K₀, and c·α^(n−k−s) has degree n − k ≤ n − 1, so it is not in K₀. Hence the stabilizer of K₀ consists of the nonzero elements of F\_q, the orbit has L members, and each is the kernel of q − 1 seeds. The same holds for U₀.

**System.** A sketch with kernel hK₀ is injective on gU₀ exactly when gU₀ ∩ hK₀ = 0, that is when U₀ ∩ g⁻¹hK₀ = 0. The zero seed preserves nothing. Taking expectations gives the convolution.

**Criterion.** This part is classical. Let ζ be a primitive L-th root of unity. The vectors (ζ^(tj))\_j, t = 0, …, L − 1, are eigenvectors of the matrix with entries f(g^(j′−j)), with eigenvalues F(ζ^t). So the matrix is invertible exactly when F has no L-th root of unity as a root, that is when gcd(F, X^L − 1) = 1. Since X^L − 1 is the product of the Φ\_d with d | L, each irreducible over the rationals, the gcd is the product of the Φ\_d that divide F, and the rank is the number of t with F(ζ^t) ≠ 0, which is L minus the degree of the gcd.

**Reduced fractions.** f(g) = 0 exactly when g = u(α)/κ(α) for nonzero polynomials u of degree below k and κ of degree below n − k. Cancelling the common factor gives a coprime pair in the same box. If two coprime pairs give the same class, then uκ′ = c·u′κ in F for a scalar c. Both sides are polynomials in α of degree at most n − 2, so the equality holds in F\_q\[t\], and the pairs agree up to scalars. So the classes with f = 0 correspond one to one to the coprime pairs of monic polynomials in the box.

**Spectrum.** Let ψ be a character of G and write ψ(a) for ψ(a(α)). Every pair of monic polynomials in the box is d·(u′, κ′) with (u′, κ′) coprime and d monic, and ψ(u)·conj(ψ(κ)) = ψ(u′)·conj(ψ(κ′)). If the box leaves room D for the degree of d, the product A\_k·conj(A\_(n−k)) counts the coprime pair 1 + q + … + q^D times, and the box smaller by one, A\_(k−1)·conj(A\_(n−k−1)), counts it 1 + q + … + q^(D−1) times. So A\_k·conj(A\_(n−k)) − q·A\_(k−1)·conj(A\_(n−k−1)) counts every coprime pair once (Lean: reduced\_weight), and equals the sum of ψ over the classes with f = 0.

For ψ = 1 one has A\_j = (q^j − 1)/(q − 1), and the number of these classes is (q^(n−1) − 1)/(q − 1) (Lean: orbit\_bad\_count), so F(1) = L minus this number, which is q^(n−1). For ψ ≠ 1 the sum of ψ over G is 0, so the transform of f is minus the sum over the classes with f = 0.

**The cases k = 1 and k = n − 1.** For k = 1, f(g) = \[g⁻¹ ∉ K₀\] and K₀ is a hyperplane. For s outside F\_q the hyperplanes K₀ and sK₀ are distinct by the orbit size. The number of points outside two distinct hyperplanes is \[n, 1\] − 2\[n−1, 1\] + \[n−2, 1\] = q^(n−2)(q − 1). So the autocorrelation of f is q^(n−1) at the identity and q^(n−2)(q − 1) elsewhere, and |F(ζ)|² = q^(n−1) − q^(n−2)(q − 1) = q^(n−2) for ζ ≠ 1. For k = n − 1 exchange the roles of U₀ and K₀.

**Several orbits.** Let f\_i(g) = \[U\_i ∩ gK₀ = 0\] for base subspaces U\_i. The stacked system is diagonal in the characters, and the component of ν along a character is determined exactly when some F\_i does not vanish at the corresponding root of unity. This is the gcd condition. By R34 the system over all k-subspaces has independent columns, so restricted to the L kernels of the orbit it has rank L.

## R40, the component rule

**Setting.** Z is nonderogatory over F\_q, R = F\_q\[t\]/(χ), C is the image of W in R, and V is the space of polynomials of degree below n − k. By R7 a seed h fails on W exactly when hc lies in V for some nonzero c in C; the case hc = 0 is included. The same holds over the algebraic closure, where the spaces are written R̄, C̄ and V̄. The form f\_W is not zero (R12), so its zero set H in R̄ is a hypersurface: each of its components has dimension n − 1.

**Fibres.** For c ≠ 0 let g = gcd(c, χ), γ = deg g and S\_c = {h : hc ∈ V̄}. Multiplication by c has the kernel (χ/g)R̄, of dimension γ, and the image gR̄. The elements of gR̄ that lie in V̄ are the products gp with deg p < n − k − γ. So dim S\_c = max(γ, n − k), and S\_c = (χ/g)R̄ when γ ≥ n − k.

**The main component.** Let U be the set of points c of the projective space of C̄ with γ(c) ≤ n − k. It is open, and it is not empty: otherwise C̄ would lie in the union of the finitely many ideals gR̄ with deg g = n − k + 1, hence in one of them, and these have dimension k − 1. Over U the spaces S\_c are the kernels of linear maps of constant rank k that depend polynomially on c. So the pairs (h, c) with c in U and h in S\_c form an irreducible variety of dimension (k − 1) + (n − k) = n − 1. Let M be the closure of its image in R̄. Then M is irreducible, lies in H, and is defined over F\_q because every step of the construction is.

**The other components.** For c outside U the space S\_c is one of the finitely many ideals (χ/g)R̄ with deg g > n − k, of dimension deg g. It is a hyperplane only when g = χ/(t − a) for an eigenvalue a. Then c spans the eigenline of a, and S\_c is E\_a = {h : h(a) = 0}. So every component of H is M or E\_a for an eigenvalue a whose eigenvector v\_a lies in W̄. Each such E\_a does lie in H, because h(a) = 0 gives h·v\_a = 0.

**M is a component when W is not invariant.** Suppose H is a union of hyperplanes E\_a. Then no unit h lies in H: the product hc is outside V̄ for every unit h and every nonzero c in C̄. Take a monic divisor g of χ of largest degree with C̄ ⊆ gR̄. Some c in C̄ has gcd(c, χ) = g; otherwise C̄ would lie in the union of the ideals g′R̄ over the proper multiples g′ of g that divide χ, hence in one of them. Write c = gu with u prime to χ/g and choose a unit h with hu ≡ 1 modulo χ/g. Then hc = g. So g is not in V̄, that is deg g ≥ n − k. But dim gR̄ = n − deg g ≤ k = dim C̄, so C̄ = gR̄ is an ideal and W is invariant. Hence for W not invariant M has dimension n − 1 and is none of the E\_a.

**Count.** For W not invariant the components of H are M and the E\_a with v\_a in W̄. M is absolutely irreducible and defined over F\_q, and E\_a is defined over F\_q exactly when a lies in F\_q. That gives 1 + e rational absolutely irreducible components. By Lang and Weil M has q^(n−1) + O(q^(n−3/2)) points over F\_q, with a constant that depends only on n and k; Cafure and Matera give the error (d − 1)(d − 2)q^(n−3/2) + 5d^(13/3)q^(n−2) with d = deg M ≤ k − e. Each rational E\_a has q^(n−1) points. A component that is not defined over F\_q has its rational points on its intersection with a conjugate, and two distinct components meet in dimension n − 2; either set has at most k²q^(n−2) rational points. So the number of failing seeds is (1 + e)q^(n−1) + O(q^(n−3/2)).

**Invariant W.** Then C = gR with deg g = n − k, a seed h fails exactly when h is not prime to χ/g, and H is the union of the E\_a over the roots a of χ/g. The number of rational components is the number of eigenvalues of Z on W that lie in F\_q, and the failure probability is the value of R33.

## R41, when every seed can fail

**Forms of degree at most q.** Let f be a form of degree k ≤ q over F\_q that vanishes at every point of F\_q^n. A monomial of f other than a pure power x\_i^q has all its exponents at most q − 1. The value of f at the unit vector e\_i is the coefficient of x\_i^k, so no pure power occurs. Hence every exponent in f is at most q − 1, and a polynomial of that kind that vanishes on F\_q^n is the zero polynomial (Lean: homogeneous\_eval\_ne\_zero). Since f\_W is a nonzero form of degree k (R12), some seed is injective on W whenever k ≤ q.

**Degree q + 1.** The values of a polynomial on F\_q^n do not change when x\_i^q is replaced by x\_i. For a form of degree q + 1 this sends x\_i^(q+1) to a power of x\_i alone, sends both x\_i^q x\_j and x\_i x\_j^q to x\_i x\_j, and leaves every other monomial as it is. Apart from the pairs named, the results are distinct monomials with all exponents at most q − 1. So f vanishes on F\_q^n exactly when f is a combination of the forms x\_i^q x\_j − x\_i x\_j^q.

**Serre's bound.** A nonzero form of degree k ≤ q in n variables has at most k q^(n−2) + (q^(n−2) − 1)/(q − 1) zeros in projective space (Serre 1991, in the form given by Datta and Ghorpade 2015). Each point has q − 1 representatives, and the zero seed fails as well, which gives at most k q^(n−1) − (k − 1) q^(n−2) failing seeds (Lean: serre\_affine).

**The search.** By Cauchy–Binet f\_W(s) = Σ\_J m\_J(s)·p\_J(W), where the m\_J are the k × k minors of O\_k(Z, s) and p(W) is the Plücker vector of W. So every seed fails on W exactly when p(W) lies in the kernel of the matrix with the entries m\_J(s), one row for each seed. A nonzero vector ω of the k-th exterior power is the Plücker vector of a subspace exactly when the vectors v with v ∧ ω = 0 form a space of dimension k, and that space is then the subspace. This is classical.

**k = n − 1.** Here V = F\_q, so a unit h fails exactly when a nonzero multiple of its inverse lies in C. If every seed fails, C contains every unit. For q ≥ 3 every element of R is a sum of two units, because R is a product of local rings whose residue fields have at least three elements; so C = R, which is impossible. For q = 2 the units span R unless both t and t + 1 divide χ, and then they span D = {c : c(0) = c(1)}. So C = D. A non-unit h fails exactly when it kills a nonzero element of D. If an irreducible p divides both h and χ, then h kills χ/p. For p other than t and t + 1 the element χ/p lies in D. The element χ/t lies in D exactly when t² divides χ, and it spans the annihilator of h = t; the same holds for t + 1. So every seed fails on D exactly when t²(t + 1)² divides χ.

**k = 3 over F₂.** Let t²(t + 1)² divide χ, g = χ/(t²(t + 1)²), v₀ = χ/t and v₁ = χ/(t + 1), and W = span(v₀, v₁, g), which is g·span(1, t(t + 1)², t²(t + 1)). Since h·v\_a = h(a)·v\_a and λ(t^i v\_a) = a^i, the matrix with the entries λ(t^i·h·c\_j) has the columns h(0)·(1, 0, 0), h(1)·(1, 1, 1) and (x₀, x₁, x₂) with x\_i = λ(t^i·h·g). Its determinant is h(0)h(1)(x₂ − x₁) = h(0)h(1)·λ(t(t + 1)·h·g). In characteristic 2, t(t + 1)g = χ/(t(t + 1)) = v₀ + v₁, so the last factor is h(0) + h(1). Hence f\_W = h(0)·h(1)·(h(0) + h(1)), which vanishes on F₂^n.

**No pencil for q ≥ 3.** The form x^q y − x y^q is the product of the q + 1 linear forms ax + by, one for each point of the projective line over F\_q. By R40 the hyperplanes among the components of H are the E\_a and possibly M. The forms h ↦ h(a) for distinct eigenvalues a are linearly independent, so a pencil of hyperplanes contains at most two E\_a, and at most three components of H lie in one pencil. So f\_W is not of the form l₁^q l₂ − l₁ l₂^q when q ≥ 3. For q = 2 the components E₀, E₁ and M = {h(0) = h(1)} of the example are a whole pencil.

## R42, chain bases

**Setting.** Let M be the space of row vectors, with x acting as right multiplication by Z. It is a module over F\[x\], the direct sum of the F\[x\]/(f\_i) with f\_t | … | f\_1, and d\_i = deg f\_i. The rows of O\_k(Z, s) are s, sx, …, sx^(k−1). A chain basis of type (k\_1, …, k\_d) is a list of seeds s\_i for which the vectors s\_i x^j with j < k\_i form a basis of M; a seed with k\_i = 0 contributes nothing. The stack of the sketches O\_(k\_i)(Z, s\_i) is an invertible matrix exactly when the s\_i form a chain basis of that type.

**Necessity.** A submodule N generated by j elements has dimension at most d\_1 + … + d\_j. To see this let f = f\_(j+1), or f = 1 if j ≥ t. The quotient N/fN is generated by j elements and killed by f, so its dimension is at most j·deg f. And fN lies in fM, which is the sum of the F\[x\]/(f\_i/f) over i ≤ j, of dimension Σ(d\_i − deg f). The two bounds add up to d\_1 + … + d\_j (Lean: submodule\_dim\_bound). Now take a chain basis with k\_1 ≥ k\_2 ≥ … and let N be generated by s\_1, …, s\_j. The other chains span M/N, so n − dim N ≤ k\_(j+1) + … + k\_d. Hence k\_1 + … + k\_j ≤ dim N ≤ d\_1 + … + d\_j, which is the majorization.

**Transfer step.** Let the s\_i form a chain basis of type (k\_i) with k\_a ≥ k\_b + 2. Let T = s\_a x^(k\_a − 1) be the last vector of chain a, and let c be the coefficient of T when s\_b x^(k\_b) is written in the chain basis. Put s\_b′ = s\_b if c ≠ 0, and s\_b′ = s\_b + s\_a x^(k\_a − 1 − k\_b) if c = 0. Replacing s\_b by s\_b′ gives a chain basis in which chain a has length k\_a − 1 and chain b has length k\_b + 1. For the proof let Q be spanned by the first k\_a − 1 vectors of chain a and by the chains other than a and b. Then M/Q has the basis s\_b, …, s\_b x^(k\_b − 1), T. For j < k\_b the vector s\_b′ x^j is congruent to s\_b x^j modulo Q, because s\_a x^(k\_a − 1 − k\_b + j) lies in Q. And s\_b′ x^(k\_b) has the coefficient c at T in the first case and c + 1 = 1 in the second. So the k\_b + 1 vectors s\_b′ x^j are a basis of M/Q. One of c and c + 1 is nonzero in every field (Lean: transfer\_choice), so the step is valid over F₂ as well.

**Dominance step.** Let λ and μ be partitions of n, λ ≠ μ, with every partial sum of λ at least that of μ. Let i be the largest index with λ\_i > μ\_i and j the smallest index above i with λ\_j < μ\_j. Such a j exists: otherwise the parts would agree above i, the partial sums up to i would be equal, and the partial sum of λ up to i − 1 would be smaller than that of μ. Between i and j the parts agree. Then λ\_i > μ\_i ≥ μ\_j > λ\_j, so λ\_i ≥ λ\_j + 2, and moving one unit from part i to part j gives a partition λ′. The partial sums of λ exceed those of μ strictly from i to j − 1, so λ′ still dominates μ, and it is closer to μ by 2 in the sum of the differences of the parts. Repeating the step reaches μ.

**Sufficiency.** The generators of the summands form a chain basis of type (d\_1, …, d\_t). Add zero seeds with empty chains to bring the number of chains to d. If (k\_i) is majorized by (d\_i), the dominance step gives a sequence of transfer steps from that type to (k\_i).

**Least number of seeds.** Let every sketch have k rows. The rows of a stack lie in the submodule generated by its seeds, so a stack of rank n needs at least t seeds, and it needs dk ≥ n rows. Conversely let d = max(t, ⌈n/k⌉). The type of n with d parts as equal as possible is majorized by (d\_i), and its parts are at most k (Lean: flattest\_le\_iff). The vectors of its chain basis are rows of the stack of the d sketches with k rows.

**Subspaces.** The outputs of one sketch with k rows on a subspace U are the sequences of length k that satisfy the recurrence of the minimal polynomial μ\_U of Z on the invariant hull of U, so σ(U) = min(k, deg μ\_U), and a stack of d sketches has d times this (R26). The bound h of R24 becomes h\_d(W) = min over U ≤ W of dim W − dim U + d·min(k, deg μ\_U). For nonderogatory Z every U has deg μ\_U ≥ dim U, so h\_d(W) = min(dim W, dk). The seeds s, sx^k, …, sx^((d−1)k) stack to the sketch O\_(dk)(Z, s). If dk ≥ n a cyclic s makes it injective. If dk ≤ q, R41 gives a seed that is injective on a subspace of dimension dk that contains W or lies in W. So the bound is attained in both cases.

**Diagonalizable Z.** Let v\_a be an eigenbasis with eigenvalues λ\_a and e\_a the dual basis of row vectors. The stack with the seeds s\_i = Σ c\_ia e\_a is the map Σ c\_ia R\_ia, where R\_ia sends w to e\_a(w) times the vector (λ\_a^j)\_(j\<k) placed in block i. Each R\_ia has rank at most one: R\_e(w) = φ\_e(w)·y\_e. If the φ\_e and the y\_e with e in a set I are both independent, the sum of the R\_e over I has rank |I| on W. By the matroid intersection theorem the largest such I has min over sets S of r₁(S) + r₂(complement of S) elements, with r₁ the rank of the φ\_e and r₂ the rank of the y\_e. For a set S let U be the common kernel in W of the φ\_e with e in S. Then dim U = dim W − r₁(S). Let A be the set of the indices a that occur in S. U lies in the span of the v\_a with a outside A, so deg μ\_U is at most the number m of distinct λ\_a with a outside A. In every block the y\_e with e outside S include those of all a outside A, and these have rank min(k, m). So d·min(k, deg μ\_U) ≤ r₂(complement of S), and h\_d(W) ≤ r₁(S) + r₂(complement of S) for every S. No stack has rank above h\_d(W) on W, so the Hall bound is attained, with coefficients 0 and 1, over every field. For spaces spanned by maps of rank one this is a theorem of Lovász (1989).

## R43, the reflection identity

**Gauss sums.** Let ψ ≠ 1 be a character of G, read as a character of F^× that is trivial on F\_q^×, let e be a nontrivial additive character of F\_q, and G(ψ) = Σ ψ(x)·e(Tr x) over x ≠ 0. For y ≠ 0 the sum of ψ(x)·e(Tr(xy)) over x ≠ 0 is conj(ψ(y))·G(ψ), and |G(ψ)|² = q^n. Both facts are classical. Let C be a subspace of dimension k and C^⊥ its orthogonal complement for the trace form. The indicator of C at x is q^(k−n) times the sum of e(Tr(xy)) over y in C^⊥. Summing ψ over C, the term y = 0 vanishes and the others give A\_C(ψ) = q^(k−n)·G(ψ)·conj(A\_(C^⊥)(ψ)), where A\_C is the sum of ψ over the points of C. In particular |A\_C| = q^(k−n/2)·|A\_(C^⊥)|.

**Polynomial subspaces.** By the proof of R39 the complement of P\_j = span(1, …, α^(j−1)) is c·P\_(n−j), for one c that does not depend on j. So A\_j = q^(j−n)·G(ψ)·conj(ψ(c))·conj(A\_(n−j)). For j = n − 1 this reads A\_(n−1) = q^(−1)·G(ψ)·conj(ψ(c)), because A\_1 = 1. Eliminating the Gauss sum gives A\_j = q^(j−n+1)·A\_(n−1)·conj(A\_(n−j)) for 1 ≤ j ≤ n − 1; for j = 0 and j = n both sides are 0.

**Transform.** By R39 the transform of f at ψ is q·A\_(k−1)·conj(A\_(n−k−1)) − A\_k·conj(A\_(n−k)). Substituting conj(A\_(n−j)) = A\_j·q^(n−1−j)/A\_(n−1) for j = k and j = k + 1 gives q^(n−k−1)·(A\_(k−1)A\_(k+1) − A\_k²)/A\_(n−1) (Lean: orbit\_transform\_factor). The count of R39 with the test subspaces g·P\_j, j ≤ k, gives q^(n−k−1)·(A\_(j−1)A\_(k+1) − A\_j A\_k)/A\_(n−1) in the same way. For j = 1 this is −q^(n−k−1)·A\_k/A\_(n−1). So the orbits of the line and of span(1, α) fail together at ψ exactly when A\_k = 0 and A\_(k+1) − A\_2 A\_k = 0, that is when A\_k = A\_(k+1) = 0. Since A\_1 = 1 and A\_(n−1) ≠ 0, this cannot happen for k = 1 or for k ≥ n − 2.

**k and n − k.** The reflection identity gives A\_(n−k)² − A\_(n−k−1)A\_(n−k+1) = q^(2(n−1−k))·conj(A\_k² − A\_(k−1)A\_(k+1))/conj(A\_(n−1))². So the criterion fails at the same characters for k and for n − k.

**n = 4, k = 2.** Write 1 + A\_2 T + A\_3 T² = (1 − ω₁T)(1 − ω₂T). Then A\_1 A\_3 − A\_2² = −(ω₁² + ω₁ω₂ + ω₂²) (Lean: two\_root\_criterion), which vanishes exactly when ω₁/ω₂ is a primitive cube root of unity. The reflection identity gives |A\_3| = q and A\_2 = A\_3·conj(A\_2)/q, so the condition A\_2² = A\_3 is the same as |A\_2|² = q.

## R44, windows of one sequence

**Cosets.** Let χ be irreducible and identify seeds with elements h of F as in R39. The window at shift m is the sketch of the seed hα^m. It fails on C exactly when hα^m·c lies in V for a nonzero c in C, that is when the class of hα^m in G lies in the set Q of the quotients v/c of a point of V by a point of C. As m varies the classes of hα^m run over the coset hH of H = ⟨α⟩. So the number of failing windows in one period is |hH ∩ Q|, and every window fails exactly when hH ⊆ Q.

**Bound.** |hH ∩ Q| is at most the number N of pairs (v, c) of points with v/c in hH. The indicator of hH is 1/I times the sum of conj(ψ(h))·ψ over the I characters ψ that are trivial on H. So N = (1/I)·Σ conj(ψ(h))·A\_V(ψ)·conj(A\_C(ψ)). The term ψ = 1 is \[k\]·\[n − k\]/I, with \[j\] = (q^j − 1)/(q − 1). For ψ ≠ 1, |A\_C(ψ)| is at most the number \[k\] of its terms, and by R43 it is at most q^(k−n/2)·\[n − k\]; the same holds for V with n − k in place of k. This gives N ≤ (\[k\]·\[n − k\] + (I − 1)·m\_k·m\_(n−k))/I with m\_j = min(\[j\], q^(j−n/2)·\[n − j\]).

## R45, seed shifts

**Transform.** Let G\_W be the indicator of the seeds that are injective on W. The shifted probabilities are the convolution of the seed law with G\_W, as in R38, so they determine the law exactly when the transform of G\_W has no zero. By Möbius inversion (R2), G\_W(θ) is the sum over V ≤ W of μ(0, V) times the indicator that θ kills V. The parameters that kill V form the subspace orthogonal to E(V), the span of the functionals θ ↦ y(T\_θ v) with v in V, and this subspace has codimension ρ(V). The transform of the indicator of a subspace is its size times the indicator of the orthogonal subspace. So the transform of G\_W at c is the sum of μ(0, V)·|Θ|·q^(−ρ(V)) over the V ≤ W with c in E(V). For a Krylov sketch E(V) is the sum of the Z^i V with i < k.

**Lowest term.** The term of V is (−1)^(dim V) times q to the power C(dim V, 2) + dim Θ − ρ(V). Collect the terms with the least exponent. If the sum of their signs is not divisible by the characteristic, the transform at c is not zero, because every other term is divisible by a higher power of q.

## R46, identity tests

**Setting.** Z is an n × n matrix over a field, ω\_s is the vector of the k × k minors of O\_k(Z, s), ω\_W that of B\_W, and A is the k-th compound of Z. Since O\_k(Z, sZ^m) = O\_k(Z, s)·Z^m, the Cauchy–Binet formula gives Δ\_W(m) = ω\_s·A^m·ω\_W. This is A29(i).

**Product.** For matrices A and B and vectors u, v, u′, v′ the sequence (u ⊗ u′)·(A ⊗ B)^m·(v ⊗ v′) is the product of u·A^m·v and u′·B^m·v′, because (A ⊗ B)^m = A^m ⊗ B^m (Lean: bilinSeq\_kronecker). So P(m) = U·B^m·V, with B the Kronecker product of the compounds of Z for the dimensions k\_j, U the tensor product of the vectors ω\_s for these dimensions, and V that of the ω\_(W\_j).

**Identity test.** Let Ψ be a monic polynomial of degree H with Ψ(B) = 0, for instance the characteristic polynomial (Lean: bilinSeq\_recurrence) or the weight polynomial of R47. The sequence U·B^m·V satisfies the recurrence of Ψ at every m ≥ 0, so its first H terms determine it, and it is zero exactly when they vanish (Lean: bilinSeq\_eq\_zero\_of\_first, and family\_identity\_test for the product of any finite family with the characteristic polynomial). A run of H zeros that starts at any shift forces every later term to be zero (Lean: bilinSeq\_eq\_zero\_of\_run). If Z is invertible, the constant coefficient of Ψ is not zero, the recurrence also runs backwards, and such a run forces the whole sequence to be zero. So if P is not zero, every run of H consecutive windows contains one that preserves every W\_j.

**Zero divisors.** For Z = diag(1, −1), s = (1, 1) and x = (1, ±1) the window with one row gives sZ^m x = 1 ± (−1)^m.

**Covering.** Let the field have characteristic zero and let L be a common multiple of the periods of R48 for the dimensions k\_j, for instance w. Fix a class a modulo L. By R48 each factor Δ\_(W\_j)(a + Lx), taken from the shift n on, is identically zero or has finitely many zeros. If no factor is identically zero on the class, P has finitely many zeros on it. So P vanishes at every shift from n on exactly when every class is a whole failing class of some W\_j; for invertible Z the recurrence runs backwards, and P then vanishes at every shift. Otherwise all but finitely many windows of an uncovered class preserve every W\_j.

## R47, the order of the product recurrence

**Weights.** Let Z be diagonalizable over an algebraically closed field, with eigenvectors v\_i and eigenvalues λ\_i. The wedge product v\_I of the v\_i with i in I is an eigenvector of the k-th compound with eigenvalue ξ\_I. The tensor products of vectors v\_(I\_1), …, v\_(I\_t) with |I\_j| = k\_j are a basis of eigenvectors of B, with the eigenvalue λ^c for c the sum of the indicator vectors of the I\_j. A vector c is such a sum exactly when there is a matrix of zeros and ones with n rows and t columns, row sums c\_i and column sums k\_j. By the Gale–Ryser theorem such a matrix exists exactly when c is nonnegative with the same sum as the k\_j and its decreasing rearrangement is dominated by the partition conjugate to (k\_j).

**Every Z.** So Ψ(B) = 0 for diagonalizable Z, where Ψ is the product of x − λ^c over the weights c. The set of weights is invariant under permutations of the coordinates, so the coefficients of Ψ are symmetric polynomials in the λ\_i with integer coefficients. They are integer polynomials in the coefficients of χ, and the entries of Ψ(B) are integer polynomials in the entries of Z. These polynomials vanish at the matrix of indeterminates, which has distinct eigenvalues over the algebraic closure of the field of rational functions. So they are zero as polynomials, and Ψ(B) = 0 for every Z over every commutative ring.

**Bounds for equal dimensions.** The weights are the c with 0 ≤ c\_i ≤ t and sum kt. Inclusion–exclusion on the upper bounds gives H(n, k, t) = Σ\_j (−1)^j C(n, j) C(kt − j(t + 1) + n − 1, n − 1). The functional U = ω\_s ⊗ … ⊗ ω\_s is invariant under permutations of the factors, so it vanishes on the kernel of the map from the tensor power to the symmetric power; B acts on the symmetric power, of dimension C(N + t − 1, t) (Lean: sym\_power\_count). Read the symmetric power as the forms of degree t in the Plücker coordinates. Then U is the evaluation at the point ω\_s, which lies on the cone over the Grassmannian, so U vanishes on the forms of the Plücker ideal. This ideal is stable under the compound of every Z, which maps decomposable vectors to decomposable vectors or to zero. The quotient is the degree-t part of the coordinate ring of the Grassmannian; its dimension is the number of semistandard tableaux of shape (t^k) with entries at most n, the box number (Hodge 1943). Every weight is the content of at least one such tableau, which gives H ≤ box number, and the quotient is no larger than the symmetric power.

**Sharpness.** Let Z have distinct eigenvalues and distinct values λ^c on the weights, and let the seed be cyclic. By R50 the coefficient of (λ^c)^m in P is the sum, over the ways to write c as a sum of indicator vectors of sets I\_j, of the products of the c\_(I\_j) of W\_j. As a function of (W\_1, …, W\_t) it is a multilinear form in the Plücker vectors whose coefficients are not zero. The Plücker vectors of subspaces span the exterior power, so the form does not vanish on all families, and hence not on a generic one. Then every weight occurs and the order is H.

**Repeated products.** For diagonalizable Z the minimal polynomial of B is the product of x − v over the distinct values v = λ^c, so the order is at most the number of these values. If W\_j has the support S\_j (R50), only the sums of one element from each S\_j occur.

## R48, the period

**Classes.** Let u(m) = ω·A^m·ω′ over a field of characteristic zero, with A the k-th compound of Z. For m ≥ n the power Z^m kills the generalized eigenspace of 0, so u(m) = Σ\_i P\_i(m) ρ\_i^m with polynomials P\_i and the distinct nonzero eigenvalues ρ\_i of A. Call ρ\_i and ρ\_j equivalent when ρ\_i/ρ\_j is a root of unity. Let L be a multiple of the orders of all these roots of unity. Then equivalent ρ have the same L-th power η, and the L-th powers of inequivalent ones have a quotient that is no root of unity (Lean: class\_nondegenerate). So u(a + Lj) = Σ\_C Q\_C(j) η\_C^j, where Q\_C(j) is the sum of P\_i(a + Lj) ρ\_i^a over the class C.

**Remainder.** By the theorem of Skolem, Mahler and Lech the zeros of this sequence in j are a finite set together with finitely many full progressions b + dj′. On such a progression the sequence is Σ\_C Q\_C(b + dj′) η\_C^b (η\_C^d)^j′ with distinct numbers η\_C^d. The functions j^e η^j with distinct η are linearly independent, so the sequence vanishes on the progression only if every Q\_C is zero. Hence the class a fails entirely or holds finitely many failing shifts.

**Identity test.** The terms u(a + Lj) are ω·(A^L)^j·(A^a ω′), a sequence of order at most N. So the class is identically zero exactly when N consecutive terms vanish (Lean: class\_identity\_test), taken from a shift a ≥ n.

**Roots of unity.** Every quotient ξ\_I/ξ\_J, and every quotient of two values λ^c, lies in the splitting field K of χ. Let Z be rational, so that K is a number field. The roots of unity of K form a cyclic group of some order w, and the field of the w-th roots of unity lies in K, so φ(w) divides the degree of K, which divides n!. Let χ have integer coefficients, and let p be an odd prime that does not divide the discriminant of its squarefree part. Then p is unramified in K, so K contains no primitive p-th root of unity, and reduction modulo a prime of K above p is injective on the roots of unity of order prime to p. The residue field has p^f elements, where f is the order of the Frobenius on the roots, the least common multiple of the degrees of the irreducible factors of χ modulo p. So w divides p^f − 1.

**Order N.** Let u be an integer recurrence of order N and let ρ\_i/ρ\_j be a root of unity of order r. If ρ\_i and ρ\_j are roots of one irreducible factor of degree d, they generate a field of degree at most d(d − 1); if of two factors of degrees d and d′, of degree at most dd′. Both numbers are at most N(N − 1), and the field of the r-th roots of unity, of degree φ(r), lies in that field. So φ(r) ≤ N(N − 1).

**Linear section.** Let Z have distinct eigenvalues. Then u(a + Lj) = Σ\_C (Σ\_(I in C) c\_I ξ\_I^a) η\_C^j with the constants c\_I of R50 and distinct η\_C. By a Vandermonde determinant the class vanishes exactly when every inner sum is zero, and c\_I = V(λ\_I)·σ\_I·Ω\_I is linear in the Plücker coordinates Ω\_I of W.

## R49, a prime at which χ is primitive

**Reduction.** χ is irreducible modulo p, so p does not divide its discriminant and p is unramified in the splitting field K. Let 𝔭 be a prime of K above p. Its residue field contains the n distinct roots of χ modulo p, which are γ^(p^i) with 0 ≤ i < n for one root γ, and it is generated by them. So it is the field with p^n elements, and γ has order p^n − 1 because χ is primitive modulo p. Number the roots λ\_i of χ so that λ\_i reduces to γ^(p^i). Then ξ\_I reduces to γ^e(I), with e(I) the sum of the p^i over i in I.

**Exponents.** Let 1 ≤ k < n. The digits of e(I) in base p are 0 or 1, so different sets have different e(I). The least value is ε = 1 + p + … + p^(k−1) and the largest is p^(n−k)·ε, and their difference is (p^(n−k) − 1)(p^k − 1)/(p − 1) = F, which is below p^n − 1 (Lean: window\_gap). So the e(I) are distinct modulo p^n − 1. The reductions of the ξ\_I are then distinct, and so are the ξ\_I.

**Orders.** Let ζ = ξ\_I/ξ\_J with I ≠ J be a root of unity of order r. Let p be odd. Then r is prime to p, as in R48, and the reduction of ζ has order r. It equals γ^(e(I) − e(J)), of order (p^n − 1)/gcd(e(I) − e(J), p^n − 1), which is at least (p^n − 1)/F. For p = 2 the field K does not contain the fourth roots of unity, because 2 is unramified. So r = r′ or r = 2r′ with r′ odd, the reduction of ζ has order r′, and r′ is at least (2^n − 1)/F. In both cases r ≥ (p^n − 1)/F, and (p^n − 1)/F > p − 1 because (p − 1)F is below p^n − 1.

**Criterion.** The order r divides w, hence G. If G is below (p^n − 1)/F there is no such ζ. Then the products are distinct and no quotient of two of them is a root of unity. Z is invertible and every nonzero seed is cyclic, because χ is irreducible. So Δ\_W is not identically zero (A29(ii)), L = 1, and E(W) is finite by R48; this is also A31(ii).

**Through the progression bound.** If a class modulo L fails entirely, E(W) contains a progression of modulus L. By A30(iii), for a seed that is not zero modulo p every run of p^n − 1 consecutive shifts holds at most F failing ones, so p^n − 1 ≤ L·F (Lean: progression\_modulus\_bound). Hence L < (p^n − 1)/F excludes a whole failing class.

## R50, certificates for one instance

**Coefficients.** Let Z have distinct eigenvalues λ\_i, right eigenvectors v\_i and the dual basis e\_i of left eigenvectors. Write s = Σ σ\_i e\_i, and let Ω be the n × k matrix of the coordinates of a basis of W in the basis v\_i. For w with coordinates ω\_i, sZ^j w = Σ\_i σ\_i λ\_i^j ω\_i. So O\_k(Z, sZ^m)·B\_W = V·D\_m·Ω, with V the k × n matrix of the λ\_i^j and D\_m the diagonal matrix with the entries σ\_i λ\_i^m. By Cauchy–Binet the determinant is the sum over I of det(V\_I)·σ\_I·ξ\_I^m·Ω\_I, and det(V\_I) is the Vandermonde product of the λ\_i with i in I. Ω\_I ≠ 0 says that the rows I of Ω are independent: I is a basis of the row matroid of Ω.

**Schur functions.** Let h\_j be the complete symmetric functions of the roots, with h\_0 = 1 and h\_j = 0 for j < 0, and e\_l the elementary ones. Let u₀ = (1, 0, …, 0) be the seed. The row vector u₀Z^m holds the coefficients of t^m modulo χ. From 1/(z − t) = (χ(z) − χ(t))/((z − t)χ(z)) modulo χ(t) and 1/χ(z) = Σ\_j h\_j z^(−n−j), the coefficient of t^j in t^m is the sum of (−1)^l e\_l h\_(m−j−l) over 0 ≤ l ≤ n − 1 − j. So u₀Z^m = (h\_m, h\_(m−1), …, h\_(m−n+1))·T, where T has the entries (−1)^(a−j) e\_(a−j) for a ≥ j and 0 otherwise. For W spanned by the columns a\_1 < … < a\_k of T^(−1), the matrix O\_k(Z, u₀Z^m)·B\_W has the entries h\_(m + a′ − a\_j) with 0 ≤ a′ < k. It is the transpose of the Jacobi–Trudi matrix of μ with μ\_j = m − a\_j + j − 1, which is a partition for m ≥ n − k. So Δ\_W(m) = s\_μ(λ), and μ is ν(J) plus the rectangle with k rows of length m − n + k, where ν(J)\_j = n − k − a\_j + j − 1.

**Coefficients of a Schur function.** Write s\_μ as a quotient of alternants (B2). In the numerator det(λ\_i^(μ\_j + n − j)) the first k columns carry the exponents ν\_j + (m − n + k) + n − j and the other columns the exponents n − j. Laplace expansion along the first k columns gives a sum over the k-subsets I. The minor of the rows I is ξ\_I^m·s\_ν(λ\_I)·V(λ\_I), and the complementary minor is the Vandermonde product of the other λ\_j. Dividing by the Vandermonde product of all the roots leaves s\_ν(λ\_I)·ξ\_I^m divided by the product of the λ\_i − λ\_j with i in I and j outside I. The sign is +, as test E43 confirms.

**Dominance.** Let |·| be an absolute value on K and let exactly one set I₀ in the support have the largest |ξ\_I|, with ξ\_(I₀) ≠ 0. Put ρ\_I = |ξ\_I/ξ\_(I₀)|, which is below 1 for the other I. Then |Δ\_W(m)| is at least |ξ\_(I₀)|^m times |c\_(I₀)| − Σ |c\_I| ρ\_I^m, and the sum over the other I decreases as m grows. So Δ\_W(m) ≠ 0 for every m ≥ m₀, the first m at which the sum is below |c\_(I₀)| (Lean: dominant\_sum\_ne\_zero). For a p-adic absolute value the same holds with the largest term in place of the sum.

**Greedy basis.** Let Z be invertible and the |λ\_i| pairwise distinct, order the indices by decreasing |λ\_i|, and let I₀ be the greedy basis of the matroid of W. By Gale's theorem the elements of I₀ dominate those of every other basis I in order: the j-th largest element of I₀ is at least as large as the j-th largest of I. Since I ≠ I₀ one of these inequalities is strict, so |ξ\_I| < |ξ\_(I₀)|.

**Residues.** If Z^M ≡ 1 modulo p, then Δ\_W(m + M) ≡ Δ\_W(m) modulo p, and a zero of Δ\_W is a zero modulo p.

**A p-adic count.** Let p be odd, not a divisor of det Z, and Z^M ≡ 1 modulo p. Then the k-th compound of Z^M is 1 + pC with an integer matrix C, and Δ\_W(a + Mx) = ω\_s·A^a·(1 + pC)^x·ω\_W = Σ\_j C(x, j)·p^j·τ\_j with the integers τ\_j = ω\_s·A^a·C^j·ω\_W. For p ≥ 3 and j ≥ 1 the valuation of p^j/j! is at least (j(p − 2) + 1)/(p − 1), so this is a power series f(x) = Σ b\_i x^i that converges on the p-adic integers, with b\_i the sum over j ≥ i of p^j τ\_j s(j, i)/j! and s(j, i) the Stirling numbers of the first kind. It is zero only if the class vanishes identically, which the identity test decides. By Strassmann's theorem the number of zeros of f in the p-adic integers is at most the largest index i at which the valuation of b\_i is least. The lower bound on the valuations shows that this index is found from finitely many τ\_j. Every integer x, positive or negative, with a failing window at the shift a + Mx is a zero of f.

**Roots of unity.** If ξ\_I/ξ\_J is a root of unity, its order divides G, so ξ\_I^G = ξ\_J^G and the characteristic polynomial of A^G has a repeated root. Conversely a repeated root gives ξ\_I^G = ξ\_J^G for two different sets, and for invertible Z the quotient ξ\_I/ξ\_J is then a root of unity. A polynomial that is squarefree modulo p is squarefree.

**Limits.** At a prime p that does not divide det Z the eigenvalues are units at every prime of K above p, and so are their products.

**Outside the Krylov family.** Let S be a k × n matrix and M an n × n matrix over a field. By Cauchy–Binet, det(S·M^m·B\_W) = ω\_S·A^m·ω\_W, with ω\_S the vector of the k × k minors of S and A the k-th compound of M. The proofs of R46, R47 and R48 use this form, the eigenvalues of A and, for the bound C(N + t − 1, t), that the same vector ω\_S stands in every factor. They do not use that S is a Krylov matrix, and they allow a different sketch for every subspace. Let M = T·D·T^(−1) with D diagonal with distinct entries. Then S·M^m·B\_W = (S·T)·D^m·(T^(−1)·B\_W), and by Cauchy–Binet the coefficient of ξ\_I^m is the minor of the columns I of S·T times the minor of the rows I of T^(−1)·B\_W. It is not zero exactly when I is a basis of both matroids. For a Krylov sketch, S·T is the Vandermonde matrix with its columns scaled by the σ\_i, and all its minors are nonzero when the seed is cyclic; this gives the formula of R50. If the products ξ\_I are distinct, the sequence is zero exactly when the two matroids have no common basis. With equal products the coefficients of one value can cancel. In the instance M = diag(8, 4, 2, 1), S with the rows (1, 1, 0, 0) and (0, 0, 1, 1) and W spanned by (1, 0, 1, 0) and (0, 1, 0, 1), the matrix S·M^m·B\_W has the rows (8^m, 4^m) and (2^m, 1), and its determinant 8^m − 4^m·2^m is zero (Lean: general\_sketch\_no\_window). For a Krylov sketch of the same M with a cyclic seed, the greedy basis {1, 2} of W has the product 32, which dominates the other three.

## R51, the seed form in Jordan coordinates

**Jordan coordinates.** Let Z be nonderogatory over F\_q with χ = Π χ\_i^(m\_i), where χ\_i is irreducible of degree d\_i. For each i choose a root λ\_i in the field with q^(d\_i) elements and column vectors v\_(i,1), …, v\_(i,m\_i) over that field with (Z − λ\_i)v\_(i,r) = v\_(i,r−1) and v\_(i,0) = 0. Raising the entries to the power q^j gives such a chain for the conjugate root λ\_i^(q^j), because Z has its entries in F\_q. Together these n vectors are a basis over the algebraic closure, because Z is nonderogatory. The coordinates of a seed s are σ\_(i,j,r) = s·v\_(i,r)^(q^j). For s in F\_q^n they are σ\_(i,j,r) = y\_(i,r)^(q^j) with y\_(i,r) = s·v\_(i,r), and s ↦ (y\_(i,r)) is a bijection from F\_q^n to the product of the spaces F\_(q^(d\_i))^(m\_i): it is linear over F\_q and injective, and both sides have q^n elements.

**Degrees.** Since Z^a v\_(i,r) = Σ\_b C(a, b) λ\_i^(a−b) v\_(i,r−b), the entry of O\_k(Z, s) in row a and in the column of the vector with the indices (i, j, r) is a linear form in σ\_(i,j,1), …, σ\_(i,j,r). So σ\_(i,j,r) occurs only in the m\_i − r + 1 columns r, …, m\_i of its block. Write the sketch as M₀ + σ\_(i,j,r)·M₁ with M₁ free of this coordinate; M₁ has rank at most m\_i − r + 1, so every k × k minor of the sketch, in any basis, has degree at most min(k, m\_i − r + 1) in σ\_(i,j,r). Every minor is a form of degree k in the coordinates.

**Normal forms.** On F\_q^n the relation σ\_(i,j,r)^q = σ\_(i,j+1,r) holds, with j taken modulo d\_i. Call a monomial reduced when all its exponents are at most q − 1. A reduced monomial is a product of powers y\_(i,r)^E with E = Σ\_j a\_j q^j and digits a\_j ≤ q − 1, so E is at most q^(d\_i) − 1 and determines the a\_j. Hence different reduced monomials are different as functions on F\_q^n, and they are linearly independent there (Lean, for coordinates in F\_q: reduced\_eval\_ne\_zero). Replacing a power σ^q by the next conjugate coordinate lowers the degree by q − 1. Repeating it ends at a reduced polynomial with the same values on F\_q^n, the normal form.

**Carry principle.** Let P be a form of degree k in the coordinates that vanishes at every seed in F\_q^n. The reduced monomials of P are their own normal forms, of degree k. Every other monomial has a normal form of degree at most k − q + 1. So in the normal form of P, which is zero, the reduced monomials of P cancel among themselves. They are independent, so P has none: every monomial of P has an exponent of at least q. For coordinates in F\_q this is an instance of the Combinatorial Nullstellensatz (Lean: carry\_free\_eval\_ne\_zero).

**One overflowing coordinate.** By the degree bound, the coordinates in which a minor can have degree q or more are the σ\_(i,j,r) with r ≤ m\_i − q + 1, when k ≥ q. Their number is ov(χ) = Σ\_i d\_i·max(0, m\_i − q + 1). Let ov(χ) = 1. Then the one coordinate x belongs to a root in F\_q, so x^q = x on F\_q^n. Write P = Σ\_e x^e P\_e, where P\_e is a form of degree k − e in the other coordinates, all of whose monomials are reduced. On F\_q^n, x^e = x^ē with 1 ≤ ē ≤ q − 1 and ē ≡ e modulo q − 1, for e ≥ 1. So the normal form of P is the sum over ē of x^ē times the sum of the P\_e with that ē. If P vanishes on F\_q^n, each of these sums is zero. Its terms have different degrees, so every P\_e is zero and P = 0.

**Consequences.** By A4 the minors are linearly independent polynomials, so a nonzero combination P of them is a nonzero form of degree k. If k ≤ q it has a nonzero value on F\_q^n (R41). If ov(χ) = 0 all its monomials are reduced, and if ov(χ) = 1 the last paragraph applies. So if k ≤ q or ov(χ) ≤ 1, no nonzero combination of the minors vanishes on F\_q^n; applied to the Plücker vector of W, some seed is injective on W. For subspaces W\_1, …, W\_t the product of the forms f\_(W\_j) is a nonzero polynomial of degree at most Σ\_j min(k\_j, m\_i) in every coordinate of χ\_i. If these sums are at most q − 1 it is reduced, hence not zero as a function, and some seed is injective on every W\_j. For squarefree χ each f\_W has degree at most 1 in every coordinate, so t ≤ q − 1 suffices.

**Irreducible χ.** For the companion matrix acting on rows, the eigenvalue λ\_l = α^(q^l) has the eigenvector (1, λ\_l, …, λ\_l^(n−1)), and the seed s has the coordinates y^(q^l) with y = Σ s\_j α^j. So R50 reads f\_W(s) = Σ\_I C\_I y^(e(I)) with C\_I = V(λ\_I)·Ω\_I and e(I) the sum of the q^l over l in I. The value lies in F\_q, so raising the formula to the power q permutes its terms: C\_(I+1) = C\_I^q, where I + 1 shifts the indices by one modulo n. A product of such forms is a polynomial in y whose exponents are sums of the e(I); as a function on the nonzero seeds it is zero exactly when, for every residue modulo q^n − 1, the coefficients of the exponents in that residue add up to zero.

**Windows.** For primitive χ the seeds α^m run through all nonzero seeds. If t ≤ q − 1, the product P(m) of the f\_(W\_j)(α^m) is therefore not identically zero, and by R46 and R47 every run of H consecutive windows contains one that preserves every W\_j.

## R52, class sums

**Criterion.** Let Z be invertible with distinct eigenvalues, and let the window sequence be Σ\_I c\_I ξ\_I^m: for a Krylov sketch by R50, for any sketch by the paragraph on sketches outside the Krylov family. Group the sets I by the value of ξ\_I, and let g\_v be the sum of the c\_I with ξ\_I = v. The sequence is Σ\_v g\_v v^m with distinct nonzero numbers v. If it vanishes at as many consecutive shifts as there are classes, a Vandermonde determinant gives g\_v = 0 for every v (Lean: class\_sums\_vanish). So W fails at every window exactly when every class sum is zero. The c\_I are linear in the Plücker coordinates Ω\_I of W, and a class with one member forces Ω\_I = 0 when the sketch has no vanishing minor.

**Cosets.** Let χ be irreducible over F\_q and let α have the period e. For the seed h the window at the shift m has the seed hα^m, so by R51 the sequence is Σ\_I C\_I h^(e(I)) (α^(e(I)))^m. Two products α^(e(I)) are equal exactly when the e(I) agree modulo e. So the coset of h fails entirely exactly when, for every residue r modulo e, the sum of C\_I h^(e(I)) over the I with e(I) ≡ r is zero.

**The example.** Let χ = t⁶ + t³ + 1 over F\_2 and k = 2; the period is 9. The six sets {l, l + 2} are alone in their classes. Identify a vector x with ω = ℓ(x), where ℓ is the first left eigenvector; then Z acts as multiplication by α and the coordinates of x in the eigenbasis are ω^(2^l). For a basis ω\_1, ω\_2 of W, Ω\_(l,l+2) is the 2^l-th power of ω\_1 ω\_2^4 − ω\_2 ω\_1^4, which vanishes exactly when ω\_1/ω\_2 lies in F\_4. So W is a line over F\_4, the field that contains α³, and it is invariant under Z³.

## R53, stacks as one sketch

**Coefficients.** Let Z = T·D·T^(−1) with D diagonal with distinct entries, and let the seeds s\_1, …, s\_d have the coordinates σ^(j) = s\_j·T. The stack S of the sketches O\_(k\_j)(Z, s\_j) satisfies S·T = the stack of the matrices V\_(k\_j)·diag(σ^(j)), where V\_k is the k × n matrix of the powers λ\_l^a with a < k. The Laplace expansion of the minor of the columns I along these row blocks gives Ω\_I(S) = Σ ± Π\_j V(λ\_(I\_j))·σ^(j)\_(I\_j), the sum over the ordered partitions (I\_1, …, I\_d) of I with |I\_j| = k\_j. Different ordered partitions give different monomials in the coordinates of the seeds, and the Vandermonde factors are not zero. So Ω\_I(S) is a nonzero polynomial in the seeds, and for generic seeds no Ω\_I(S) vanishes.

**Dominance.** Then the window sequence of S on W has the coefficients Ω\_I(S)·Ω\_I(W), which are nonzero exactly on the bases of the matroid of W. If Z is invertible and the |λ\_i| are pairwise distinct, the greedy basis has the only product of largest absolute value, as in R50, and the same threshold m₀ bounds the failing shifts.

## R54, weights of bases

**Setting.** Let G be a k × n matrix over a field F with every k × k minor \[G\]\_J nonzero, let e\_0 < e\_1 < … < e\_(n−1) be integers, and for α ≠ 0 put D\_α = diag(α^(e\_j)) and A\_α = G·D\_α. Let W have dimension k, with basis matrix B\_W and Plücker coordinates \[W\]\_J, the minors of B\_W on the rows J. The bases of W are the sets J with \[W\]\_J ≠ 0, and e(J) is the sum of the e\_j with j in J.

**Expansion.** The minor of G·D\_α on the columns J is \[G\]\_J·α^(e(J)). By the Cauchy–Binet formula det(A\_α B\_W) is the sum over J of \[G\]\_J·\[W\]\_J·α^(e(J)). Collected by weight it is the sum of c\_w·α^w, with c\_w the sum of \[G\]\_J·\[W\]\_J over the bases of weight w.

**The two extreme terms.** The bases of W are the bases of a matroid on {0, …, n − 1}, the linear matroid of the rows of B\_W. Take the elements in increasing order. By Gale's theorem there is a basis J\_min = {a\_1 < … < a\_k} with a\_i ≤ b\_i for every basis {b\_1 < … < b\_k} and every i; it is the basis that the greedy algorithm picks. The e\_j increase strictly, so every other basis is heavier than J\_min. In the same way there is a basis J\_max that lies above every basis place by place, and every other basis is lighter. So c\_w = 0 below e(J\_min) and above e(J\_max), and the two extreme coefficients are the single terms \[G\]\_J·\[W\]\_J for J = J\_min and J = J\_max, which are not zero.

**The count.** Hence det(A\_α B\_W) = α^(e(J\_min))·P(α), where P is a polynomial of degree width(W) = e(J\_max) − e(J\_min) with P(0) ≠ 0. A nonzero α at which A\_α is not injective on W is a root of P, so there are at most width(W) of them (Lean: nonzero\_roots\_le\_width). The lightest set is {0, …, k − 1} and the heaviest {n − k, …, n − 1}, so width(W) is at most the sum of the k largest e\_j minus the sum of the k smallest. For e\_j = j this is k(n − k), and the degree e(J\_max) of the determinant is at most nk − C(k + 1, 2).

**The condenser of Forbes and Shpilka.** Let γ have multiplicative order at least n and G = (γ^(ij)) with 0 ≤ i < k and 0 ≤ j < n. The minor \[G\]\_J is the product of the γ^b − γ^a over the pairs a < b in J, which is not zero, and G·diag(α^j) has the entries (γ^i·α)^j. This is the family of B24. Theorem 4.1 of Forbes and Shpilka is the bound nk − C(k + 1, 2) for all α; their proof is the expansion above with the uniqueness of the heaviest basis, obtained by an exchange argument. The bound k(n − k) for nonzero α is the count that B24 credits to Guo. Using both extreme bases gives it at once, and gives the width as a bound for each subspace.

**Several subspaces.** The nonzero α at which some W\_i fails are roots of the product of the polynomials P\_i, so there are at most the sum of the width(W\_i).

**Windows.** Let Z be diagonalizable with the eigenvalues λ\_j = γ^(e\_j), pairwise distinct, and let the seed have the coordinates σ\_j ≠ 0 in the eigenbasis. In these coordinates O\_k(Z, sZ^m) = V·diag(σ\_j)·D\_α with α = γ^m and V = (λ\_j^i), and the minors of V are Vandermonde determinants in distinct nodes. So the window at shift m is A\_α with G = V, applied to diag(σ\_j)·W, which has the bases of W. Distinct shifts modulo the order of γ give distinct α. So at most width(W) shifts fail in a period of γ, and at most width(W) in all when γ is not a root of unity. The products ξ\_J = γ^(e(J)) of two bases of equal weight coincide, so the hypothesis of A29(ii) does not hold. When the powers γ^w of the weights in play are distinct, the order of the recurrence of Δ\_W is the number of weights w with c\_w ≠ 0, at most width(W) + 1. Over the real or complex numbers with |γ| > 1 the heaviest basis is the dominant product of R50.

**Signs.** Let F be ordered, let every \[G\]\_J be positive and α > 0. By Descartes' rule of signs the positive roots of P are at most the sign changes in the sequence of the c\_w. If the \[W\]\_J all have one sign, so have the c\_w, and no α > 0 fails. For V with nodes 0 < λ\_0 < … < λ\_(n−1) every minor is positive, and this is the last statement of R28 for this family.

**The shift, and A37.** Let Z = C\_(t^n)^T, so that row i of O\_k(Z, s) is i zeros followed by s\_0, …, s\_(n−1−i). For the seed s(α) = (u\_0, u\_1·α, …, u\_(n−1)·α^(n−1)) the entry in row i and column c is u\_(c−i)·α^(c−i). So O\_k(Z, s(α)) = diag(α^(−i))·T\_k(u)·diag(α^c), where T\_k(u) = (u\_(c−i)) is the triangular Toeplitz matrix of A37. Let u\_m = h\_m(1, γ, …, γ^(n−1)), the complete homogeneous symmetric polynomial; its generating function is the product of the 1/(1 − γ^(j−1)·t) for j = 1, …, n. The minor of T\_k(u) on the columns l\_0 < … < l\_(k−1) is, up to sign, the Jacobi–Trudi determinant of the partition λ with the parts l\_b − b, which is the Schur function s\_λ(1, γ, …, γ^(n−1)); λ has at most k parts and largest part at most n − k. By the principal specialization (B23) it equals a power of γ times the product, over the cells x of λ, of (1 − γ^(n+c(x)))/(1 − γ^(h(x))). The contents c(x) lie between −(k − 1) and n − k − 1, so the exponents n + c(x) lie between n − k + 1 and 2n − k − 1, and the hook lengths h(x) are at most n − 1. Let γ have order d ≥ n. The denominators are not zero. If d ≥ 2n − k no numerator vanishes, and every minor is nonzero. If n ≤ d ≤ 2n − k − 1, a partition in the box with a cell of content d − n has a vanishing minor. So for γ of order at least n the minors of T\_k(u) are all nonzero exactly when the order is at least 2n − k. With that, the count applies to G = T\_k(u) and e\_j = j. With k factors in the generating function, u\_m = h\_m(1, γ, …, γ^(k−1)), the exponents k + c(x) lie between 1 and n − 1, so every minor of order k is nonzero as soon as the order of γ is at least n. Test E29 had found both facts by enumeration.

## Greedy bases: Gale's theorem, used in R50 and R54

Let M be a matroid on the ordered set {0, …, n − 1}. In R54 its bases are the sets J with \[W\]\_J ≠ 0, the sets of k independent rows of B\_W. The greedy basis {g\_1 < … < g\_k} is found by scanning the elements in increasing order and keeping an element when it is independent of those already kept.

Claim. For every basis {b\_1 < … < b\_k}, g\_i ≤ b\_i for all i.

Proof. Suppose not, and let i be the least index with g\_i > b\_i. The sets {b\_1, …, b\_i} and {g\_1, …, g\_(i−1)} are independent, of sizes i and i − 1. By the exchange property some b\_j with j ≤ i lies outside the second set and is independent of it. Now b\_j ≤ b\_i < g\_i. When the scan reached b\_j, the elements kept so far were among g\_1, …, g\_(i−1), so b\_j was independent of them and was kept. Then b\_j is one of the g's, and being smaller than g\_i it is among g\_1, …, g\_(i−1). This contradicts the choice of b\_j.

Consequence. For weights e\_0 < … < e\_(n−1) the greedy basis J\_min has e(J\_min) < e(B) for every other basis B, because g\_i ≤ b\_i for all i with strict inequality somewhere. The same argument in the reverse order gives a basis J\_max that is heavier than every other. So the lowest and the highest power of α in det(A\_α B\_W) each come from one basis, with the nonzero coefficient \[G\]\_J·\[W\]\_J. This makes R50 and R54 independent of Gale's paper.

## R54, the strong form and more rows

Strong form. Let M(α) = A\_α B\_W, and let α\_0 ≠ 0 with rank M(α\_0) = k − r. Choose an invertible constant matrix Q whose last r columns span the kernel of M(α\_0). The last r columns of M(α)·Q vanish at α\_0, so each of their entries is divisible by α − α\_0, and det M(α) is divisible by (α − α\_0)^r. So α\_0 is a root of the determinant of multiplicity at least its rank loss r. The determinant is α^(e(J\_min)) times a polynomial of degree width(W) with nonzero constant term. Hence the rank losses over all nonzero α, in any extension field, add up to at most width(W).

More rows. Let G = (γ^(ij)) with t ≥ k rows and e\_j = j, with γ of order at least n, and put ℓ = t − k + 1. Row i of A\_α is the vector ((αγ^i)^j), which is row 0 of A\_β at β = αγ^i. So the rows i, …, i + k − 1 of A\_α form the sketch with k rows at αγ^i. The sketch with t rows has rank at least the rank of each of these ℓ blocks, so its rank loss at α is at most the rank loss of the sketch with k rows at each of α, αγ, …, αγ^(ℓ−1). Take seeds α\_1, α\_2, … whose sets {α, αγ, …, αγ^(ℓ−1)} are pairwise disjoint, for example the powers of γ^ℓ. Then ℓ times the sum of the rank losses of the sketch with t rows over these seeds is at most the sum of the rank losses of the sketch with k rows over all nonzero α, which is at most width(W) by the strong form. So the rank losses add up to at most width(W)/ℓ, and at most ⌊width(W)/ℓ⌋ of these seeds fail. Test E46 checks both statements.

## Strassmann's theorem, used in R50

Statement. Let K be a field that is complete for a non-archimedean absolute value, with ring of integers O, and let f(X) = Σ f\_n X^n have coefficients that tend to 0 and are not all 0. Let N be the largest index with |f\_N| = max |f\_n|. Then f has at most N zeros in O.

Proof, by induction on N, after Cassels. If N = 0 and b is in O, then |Σ\_(n ≥ 1) f\_n b^n| ≤ max\_(n ≥ 1) |f\_n| < |f\_0|, so f(b) ≠ 0. Let N > 0 and f(b) = 0 with b in O. For c in O,

f(c) = f(c) − f(b) = Σ\_(n ≥ 1) f\_n (c^n − b^n) = (c − b)·Σ\_(n ≥ 1) f\_n Σ\_(j < n) c^j b^(n−1−j) = (c − b)·g(c),

where g(X) = Σ\_(j ≥ 0) g\_j X^j with g\_j = Σ\_(r ≥ 0) f\_(j+1+r) b^r. The double series may be summed in either order because its terms tend to 0. Now |g\_j| ≤ max\_(n > j) |f\_n| ≤ |f\_N| for every j. For j = N − 1 the first term of g\_j is f\_N and the others are smaller, so |g\_(N−1)| = |f\_N|. For j > N − 1 every term is smaller than |f\_N|, so |g\_j| < |f\_N|. Thus g satisfies the hypotheses with N − 1 in the place of N and has at most N − 1 zeros in O. A zero c of f is b or a zero of g, so f has at most N zeros.

## R43 in the language of L-functions

Let χ be irreducible of degree n, F = F\_q\[t\]/(χ), and ψ a nontrivial character of F^× that is trivial on F\_q^×. Then ψ is an even Dirichlet character modulo χ. Its L-function L(u, ψ) = Σ ψ(f)·u^(deg f), over the monic polynomials f prime to χ, is a polynomial of degree at most n − 1 with L(1, ψ) = 0, and L(u, ψ) = (1 − u)·P(u, ψ) with P of degree n − 2 whose inverse roots have absolute value √q ([Keating and Rudnick 2014](https://doi.org/10.1093/imrn/rns220), Section 3).

The sum A\_j of R39, the sum of ψ over the monic polynomials of degree below j, is the coefficient of u^(j−1) in P. So A\_n = L(1, ψ) = 0, the absolute value of A\_(n−1) is q^((n−2)/2), and the reflection identity of R43, A\_j = q^(j−n+1)·A\_(n−1)·conj(A\_(n−j)), is the functional equation of P. For n = 4 the polynomial P is 1 + A\_2 u + A\_3 u², and the criterion of R43 fails, A\_2² = A\_3, exactly when its two inverse roots differ by a primitive cube root of unity. Test E46 confirms these statements for four polynomials χ to eleven digits.

## R55 to R62, the additions of 13 December 2026

**R55.** Let R = Z/N. The submodule U lies in K\_s exactly when the seed, read as a homomorphism from R^n to R, vanishes on D(U). The homomorphisms that vanish on a submodule D are those of R^n/D to R, and a finite R-module M has exactly |M| homomorphisms to R, because Hom(M, Z/N) is the character group of M. So N^n/|D(U)| seeds vanish on D(U), which is the first item. The events U ≤ K\_s have the probabilities g(U) = Σ Pr\[K\_s = K\] over K ≥ U, and Möbius inversion in the finite lattice of submodules of W gives the second. The interval from K to U is the lattice of subgroups of U/K, which is the product of the lattices of its primary parts, and the Möbius function of a p-group is (−1)^d p^(d(d−1)/2) for an elementary abelian group of rank d and 0 otherwise (Hall). U/K is a product of elementary abelian groups exactly when rad(N) kills it. For K = 0 the sum runs over the subgroups of the socle, which is R5. Third item: in ⊕ (Z/p^j)^(b\_j) the elements killed by p^r form ⊕ (Z/p^min(j, r))^(b\_j), of order p to the Σ b\_j min(j, r). The difference ℓ\_r − ℓ\_(r−1) is the number of summands of order at least p^r, and a second difference gives b\_r. Fourth item: |K\_s\[p^r\]| is the number of w in W\[p^r\] with Rw ≤ K\_s; take the mean and use the first item for U = Rw.

**R56.** Let A(U) be the kill set of U, a subspace of Θ of codimension ρ(U). The evaluation map sends Θ into Hom(U, Y/N), of dimension m·dim U, with kernel A(U); so ρ(U) ≤ m·dim U. If U ≤ V then A(V) ≤ A(U). Next A(U + V) = A(U) ∩ A(V), and A(U ∩ V) contains A(U) + A(V). Hence ρ(U + V) = ρ(U) + ρ(V) − codim(A(U) + A(V)) ≤ ρ(U) + ρ(V) − ρ(U ∩ V). Dual: let C be the image of Θ in the m × n matrices, so that ρ(U) = dim C − dim C\_U with C\_U the members that vanish on U, and ρ(X) = dim C. For the trace form the dual of the space of all matrices that vanish on U is the space of those that vanish on U⊥, of dimension m·dim U. So the members of the dual of C that vanish on U form the dual of C + (matrices vanishing on U⊥), of dimension mn − dim C − m·dim U + dim C\_(U⊥). Subtracting from mn − dim C gives ρ of the dual at U as m·dim U − dim C\_(U⊥) = m·dim U − ρ(X) + ρ(U⊥).

**R57.** For s ≠ 0 the elements s and αs are independent over F₂, because α is not in F₂; their span has four elements and t must avoid it. That gives 7·4 = 28. Write χ\_a(x) = (−1)^Tr(ax). The transform at (a, b) is Σ\_(s ≠ 0) χ\_a(s)·Σ χ\_b(t) over the t outside the span. For b = 0 the inner sum is 4 and the outer sum of χ\_a over s ≠ 0 is −1 for a ≠ 0. For b ≠ 0 the inner sum is −4 when χ\_b is trivial on the span and 0 otherwise. Triviality means Tr(bs) = 0 and Tr(bαs) = 0, two independent conditions on s, so exactly one nonzero s₀ satisfies them and the transform is −4·χ\_a(s₀). Deconvolution: the shifted probabilities are the convolution of the law with the indicator, so their transform is the product of the two transforms, and division is possible because the second has no zero.

**R58.** For a fixed I the condition A R\_t U ≤ I is linear in t, so R1 gives the first formula. The events J\_t ≤ I have the probabilities Σ Pr\[J\_t = J\] over J ≤ I, and Möbius inversion on the subspaces of the middle space gives the second. Given t, the event B U ≤ N is L\_s J\_t ≤ N, which is linear in s and has probability q^(−ρ\_L(J\_t, N)) by R1, because s is independent of t. Averaging over t gives the third. The Möbius inversion of R2 uses only the events V ≤ K for a random linear map, not the way the map depends on its parameters, so it applies to B. For several tests the conditions on t are still linear, jointly, and so are those on s given t.

**R59.** A point x is not incident with q^(n−1) of the hyperplanes, and two different points are both not incident with L − 2H + (q^(n−2) − 1)/(q − 1) = (q − 1)q^(n−2) of them, where L = (q^n − 1)/(q − 1). That is the product D Dᵀ. Its eigenvalues are q^(n−2) on the vectors of sum 0 and q^(n−2)(1 + (q − 1)L) = q^(2n−2) on the constants. The probability Pr\[sx ≠ 0\] is the sum of D over the classes of s weighted by their masses, so the masses of the classes are determined, and the mass at 0 is what remains.

**R60.** p(x, s₀x) is the probability that (s − s₀)x = 0, which depends on the point x only. If s = s₀ all L points count, and otherwise the H points of a hyperplane. So the sum is L·Pr\[s = s₀\] + H·(1 − Pr\[s = s₀\]), and L − H = q^(n−1).

**R61.** An alternating matrix of odd order is singular. The Hall bound is 3 because no subspace U is sent by all members into a subspace of smaller dimension. In the 6 × 6 matrix the leading block of order 4 is \[0, I; −I, 0\], which is invertible, and its Schur complement is −(BC − CB) with B = E₁₂ and C = E₂₁, that is, E₂₂ − E₁₁.

**R62.** The j-th sketch kills U exactly when A\_jθ is annihilated by E\_j(U), that is, when θ is annihilated by the pulled-back functionals A\_j\*E\_j(U). All sketches kill U when θ is annihilated by the sum of these spaces, a subspace of codimension equal to its dimension. This is R1 for the family θ ↦ (members at A\_jθ), which is linear in θ.

## R63 to R68, the combinations

**R63.** The restriction to U, read modulo N, is a linear map ev from Θ to Hom(U, Y/N), and the law of the restricted member is the image of P under ev. The Fourier coefficient of an image law at a functional λ is the coefficient of P at λ∘ev, and the functionals λ∘ev are exactly the elements of E(U). So the test on U gives the coefficients of P on E(U), and since a law on the image of ev is the inverse transform of those coefficients, it gives nothing else. The image has q^ρ(U) elements, hence q^ρ(U) − 1 independent numbers. If the spaces E(U) of a collection cover the dual, all coefficients of P are known. If a frequency ω is in none of them, the uniform law and the uniform law plus a small multiple of the real part of the character of ω have the same test laws and differ. One row: E of the line of x is the line of the functional s ↦ sx, and these lines split the nonzero functionals. Matrices: for Θ the space of all m × n matrices, E(U) consists of the functionals θ ↦ tr(Fᵀθ), for m × n matrices F with the row space of F in U, so the subspaces of dimension j reach the F of rank at most j. The example over F₂ is the frequency F = I, of rank 2. Shifted injectivity: the probabilities are the convolution of P with the indicator of the good members, so P is determined exactly when the transform of the indicator has no zero.

**R64.** By R1 the two probabilities are q^(−ρ) for the dual at U and for C at U⊥. By the dual formula of R56, ρ of the dual at U is m·dim U − dim C + ρ(U⊥), which is the statement. For the Krylov family the member of the seed s has the rows sZ^i, and a matrix with rows r\_i is orthogonal to all of them exactly when Σ s Z^i r\_iᵀ = 0 for every s.

**R65.** Over Z/N the kill set A(U) of a submodule is a subgroup of the seeds with |A(U)|·|D(U)| = N^n, by R55. As in R56, A(U + V) = A(U) ∩ A(V) and A(U ∩ V) contains A(U) + A(V), so |A(U + V)|·|A(U ∩ V)| ≥ |A(U)|·|A(V)|, which is the submodular inequality for log |D|. Monotonicity is clear, and D(U) is a sum of m homomorphic images of U, so |D(U)| ≤ |U|^m.

**R66.** For a single vector the image A R\_t x is uniform on the space E\_x, of dimension ρ\_R(x), and given the image y the left seed kills it with probability q^(−ρ\_L(y)); this is R58 for a line. Every nonzero kernel vector of B in W comes with its q − 1 multiples. For the lower bound, J\_t is contained in J\*, the kill set of J\* is contained in that of J\_t, so each term of R58 is at least q^(−ρ\_L(J\*, N)).

**R67.** Let U ≤ W be sent by all members into a subspace S. A blow-up sends U ⊗ F^d into S ⊗ F^d, so its rank on W ⊗ F^d is at most d·(dim W − dim U + dim S); the minimum over U is d·h(W). The blow-up by the scalar blocks θ\_i·I is T\_θ ⊗ I, of rank d times the rank of T\_θ. Last, a blow-up with blocks B\_i sends w ⊗ e₁ to the vector whose r-th block is T\_θ w for the parameter θ with coordinates (B\_i)\_(r1). If the blow-up is injective, so is the stack of these d members.

**R68.** The rows sZ^i, i in S, are the stack of the one-row sketches with the seeds sZ^i = A\_iθ for θ = s and A\_i the map s ↦ sZ^i. The functionals of the i-th sketch on U pull back to s ↦ sZ^i u, u in U, so R62 gives ρ(U) = dim Σ Z^i U over i in S.

## R69 to R75, the second set of additions of 13 December 2026

**R69.** *Formula.* With χ\_ξ the characters of Θ and f̂(ξ) = Σ f(θ)χ\_ξ(θ), the sum Σ\_ξ P̂(ξ)ĝ(−ξ) equals Σ P(θ)g(θ′) Σ\_ξ χ\_ξ(θ − θ′) = |Θ|·Σ P(θ)g(θ). The set Ω is a union of subspaces, so it contains 0 and is closed under ξ ↦ −ξ. *Sufficiency.* If ĝ vanishes outside Ω, the formula uses the coefficients of P on Ω only, and R63 says that the observations give them. *Necessity.* Let ĝ(ω) ≠ 0 with ω outside Ω. Let F(c) be the sum of g over the θ with ω(θ) = c, and h(θ) = F(ω(θ)) − F̄, with F̄ the mean of F. The coefficients of g at the multiples of ω are the transform of F, so F is not constant. For each readout, ω is not in the image of L\_i\*, so ω takes every value equally often on each coset of ker L\_i, and h sums to 0 on each coset. For small ε the function uniform + εh is a law with the readout laws of the uniform law, and its mean of g exceeds the uniform one by ε·Σ\_c (F(c) − F̄)² > 0. *Sums of functions.* A function has the form f(L\_i θ) exactly when it is constant on the cosets of ker L\_i, that is when its transform vanishes outside the annihilator of ker L\_i, which is the image of L\_i\*. The sums of such functions are the functions whose transform vanishes outside Ω, a space of dimension |Ω|. *Joint law.* The pair (L\_1, L\_2) is one readout, and the image of its adjoint is the sum of the two images. *Any observations.* If g is a constant plus a combination of the functions in 𝒪, then Q is determined. Otherwise some h of mean 0 is orthogonal to 𝒪 and not to g, and uniform + εh has the same observations and another mean of g. For kill probabilities, the indicators of U ≤ K\_θ and the indicators of K\_θ = K span the same space, by Möbius inversion on the subspaces of W. For shifts, the observations are the means of the translates of the indicator f of the good members. The transform of a translate is a character times f̂, and the characters span all functions of the frequency, so the translates span the functions whose transform vanishes at the zeros of f̂. *Preservation.* The indicator of injectivity on W is a function of the restriction to W, an m × k matrix, and its transform is the product of R38 with n = k, which has no zero. The frequencies of the restriction are the frequencies of T with row space in W, so Ω must contain them all, and then R63 gives the whole law of the restriction. Proper subspaces reach only the ranks below k. For the two laws of R63 the difference of the means is the coefficient 1/64 times f̂(I) = 2, which gives 6/16 and 6/16 + 2/64. With the kill probability of W added, R2 expresses p\_W through kill probabilities of subspaces of W, and those of proper subspaces are read from the laws of the restrictions. *Moments.* By the proof of R38 the transform of the indicator of TU = 0 is q^(m(n − dim U)) on the frequencies with row space in U and 0 elsewhere. Summing over the U of dimension d in W gives a positive value exactly on the frequencies of rank at most d with row space in W.

**R70.** A linear map whose kernel on W has dimension δ kills exactly \[δ, d\] subspaces of W of dimension d, so S\_d is the mean of \[δ, d\]. For δ ≥ 1 the sum of (−1)^d q^C(d,2) \[δ, d\] over d ≤ j equals (−1)^j q^C(j+1,2) \[δ − 1, j\] (Lean: q\_bonferroni, by induction on j with the Pascal rule), which is 0 for δ ≤ j. For δ = 0 the sum is 1. Taking means gives the formula, and the sign of the right side gives the sandwich. *Equality.* The remainder is the mean of a quantity that is positive exactly when δ > j. *Interpolation.* q^C(d,2) \[δ, d\] is the product of N − \[i,1\] over i < d, divided by the product of \[i,1\] over 1 ≤ i ≤ d. So the truncated sum is a polynomial of degree at most j in N. It is 1 at N = 0 and, by the identity, 0 at N = \[δ,1\] for 1 ≤ δ ≤ j. The product of 1 − N/\[i,1\] has the same degree and the same j + 1 values. *Sharper bounds.* If a polynomial R of degree at most j is at least the indicator of N = 0 at every N = \[δ,1\] with δ ≤ k, then p\_W ≤ E R(N), and E R(N) is a combination of S\_1, …, S\_j, because the powers of N up to j are combinations of the q^C(d,2)\[δ, d\] with d ≤ j. In particular E N = S\_1 and E N(N − 1) = q(q + 1)S\_2. The polynomial 1 − N/\[k,1\] is 1 at 0 and nonnegative up to \[k,1\]. The polynomial (1 − N/a)(1 − N/b) with a = \[t,1\] and b = \[t+1,1\] is 1 at 0 and nonnegative at every value of N, because N takes no value strictly between a and b. The polynomial (1 − N)(1 − N/\[k,1\]) is 1 at 0 and at most 0 for 1 ≤ N ≤ \[k,1\], which gives the lower bound. Each bound is an equality exactly when the law of N sits on 0 and the roots.

**R71.** The θ with T(θ, U, B) = 0 are those annihilated by the functionals in T(U ⊗ B), a subspace of codimension dim T(U ⊗ B); a uniform θ lies in it with probability q to minus that dimension. The same argument at the other two sites gives the other two formulas. *Cut ranks.* With U = W and B the functionals vanishing on N, dim T(W ⊗ B) is ρ\_N(W) by definition. T(Θ ⊗ W), read modulo N, is the span of the images, of dimension σ\_N(W). T(Θ ⊗ B), restricted to W, is the span of the functionals w ↦ y(T\_θ w), whose common kernel in W is the intersection of the K\_θ; its dimension is ι\_N(W). Exchanging the parameter and output sites exchanges the first two spans. *First moment.* For a vector w the kill exponent in the parameter slicing is the rank of the matrix with entries T(θ\_a, w, y\_b), and in the output slicing it is the rank of the transpose. The mean kernel size is the sum over w of the kill probability of w, in both slicings. *Bias.* The mean of the character of T(θ, w, y) over the three sites is the probability that T(θ, w, ·) = 0 for uniform θ and w, which is q^(−k) times the mean kernel size, that is q^(−k)(1 + (q − 1)S\_1). *Krylov.* T(s, x, e\_i) = sZ^i x, so the functional with coordinates b\_0, …, b\_(m−1) gives the member w ↦ (s ↦ s·b(Z)w), which is b(Z) on W. b(Z) kills U exactly when μ\_U divides b, and the multiples of μ\_U of degree below m form a space of dimension max(0, m − deg μ\_U). The shared first moment gives the mean kernel size as q^(−m) times the sum of |W ∩ ker b(Z)|. The term b = 0 is q^k, and subtracting 1 from each of the q^m terms gives (q − 1)S\_1 = q^(−m)(q^k − 1 + Σ (q^(κ\_b) − 1)) over b ≠ 0. A nonzero b with κ\_b > 0 has a factor in common with χ.

**R72.** For x = a(Z)x₀ the row s·b(Z) gives s·(ba)(Z)x₀. So the functionals of the sketch on U are the s ↦ s·v(Z)x₀ with v in B·U, the kill set is the annihilator of the image of B·U, and R1 gives the exponent dim(B·U). The rows from U on the inputs from B give the same functionals, which is the exchange. *Lower bound.* For irreducible χ the algebra is the field with q^n elements. By the theorem of Hou, Leung and Xiang, dim(BU) ≥ dim B + dim U − dim H, where H is the subfield of the x with x·BU ⊆ BU. For prime n, H is F\_q or the whole field, and in the second case BU is the whole field. *Windows without the theorem.* D\_(j+1)(U) = D\_j(U) + Z·D\_j(U). If this equals D\_j(U), then D\_j(U) is invariant and the sequence is constant from there on. So the dimension grows by at least 1 at each step until the space is invariant, and for irreducible χ the only invariant spaces are 0 and the whole space. *Equality for windows.* Let P\_j be the polynomials of degree below j, and let dim(P\_m U) = m + d − 1 ≤ n − 2 with m, d ≥ 2. By the previous step dim(P\_j U) = d + j − 1 for every j ≤ m, in particular dim(P\_2 U) = dim P\_2 + dim U − 1 ≤ n − 2. Theorem 3 of Bachoc, Serra and Zémor gives g, g′ and a with P\_2 = g·span(1, a) and U = g′·span(1, a, …, a^(d−1)). Since g and ga lie in span(1, t), g = γ + δt and ga = α + βt with αδ − βγ ≠ 0. Hence U = g′g^(−(d−1))·span((α + βt)^i (γ + δt)^(d−1−i)) = c·P\_d, because these d products of two independent linear forms are a basis of P\_d. The space c·P\_d corresponds to span(y, Zy, …, Z^(d−1)y) with y = c(Z)x₀. Conversely P\_m·cP\_d = cP\_(m+d−1). *Count.* cP\_d = c′P\_d exactly when c/c′ stabilizes P\_d. The stabilizer is a subfield contained in P\_d, because P\_d contains 1, so for prime n and d < n it is F\_q.

**R73.** *Cut ranks.* The blow-up is the Kronecker product with the family of all d × d matrices, whose cut ranks are (d², d, d), and cut ranks multiply (R24). *Hall bound.* If all members send U into S, all blow-ups send U ⊗ F^d into S ⊗ F^d, so the Hall bound of the blow-up is at most d·h. Conversely let Ũ be a subspace of W ⊗ F^d and S̃ the span of its images under all blow-ups. Since (1 ⊗ B′)(A ⊗ B) = A ⊗ B′B, the space S̃ is invariant under the matrices 1 ⊗ B′. Since (A ⊗ B)(1 ⊗ B′) = A ⊗ BB′, the span Ũ′ of the (1 ⊗ B′)Ũ has the same image span S̃, and it contains Ũ. A subspace invariant under all 1 ⊗ B′ is of the form U ⊗ F^d, and then S̃ = S ⊗ F^d with S the span of the images of U. So dk − dim Ũ + dim S̃ ≥ d(k − dim U + dim S) ≥ d·h. *Field.* The regular representation embeds the field with q^d elements in the d × d matrices over F\_q. A blow-up with blocks β\_a in that subfield is the map T\_θ over the larger field, θ = (β\_a), written over F\_q, and its rank over F\_q is d times its rank over the larger field. This gives the middle inequality; the first is clear and the last is R67. *Stack.* Let ω\_1, …, ω\_d be a basis of the larger field over F\_q and θ = Σ ω\_r θ^(r) with the θ^(r) over F\_q. For an input w over F\_q, T\_θ w = Σ ω\_r T\_(θ^(r)) w with each T\_(θ^(r)) w over F\_q, and this vanishes exactly when every term does. For a subspace U over F\_q, R1 over the larger field gives the kill probability (q^d)^(−ρ(U)), which is the q^(−dρ(U)) of R26.

**R74.** *Blocks.* The map θ ↦ (T(θ, u, b)), for u in a basis of U and b in a basis of B, is a linear readout, and the image of its adjoint is T(U ⊗ B). R63 gives the coefficients on that space. *Ranks.* An element C of rank at most j lies in U ⊗ Y\* for a U of dimension at most j, and in X ⊗ B for a B of dimension at most j; conversely the elements of U ⊗ Y\* and of X ⊗ B have rank at most the dimension of U or B. So the union of the T(U ⊗ Y\*) over the U of dimension j, the union of the T(X ⊗ B) over the B of dimension j, and the image of the elements of rank at most j are one set. R69 then gives the same determined expectations for both kinds of test. *Krylov.* By R72 the block (U, B) gives the functionals of B·U, and v = 1·v when B contains 1. *Spectral masses.* By the proof of R38 the indicator of TU = 0 is q^(−m·dim U) times the sum of the characters of the frequencies with row space in U. Taking the mean under the law and summing over the U of dimension d, a frequency of rank r is counted once for every U of dimension d that contains its row space, that is \[k − r, d − r\] times. The transform is triangular with ones on the diagonal, hence invertible. The transform φ of the indicator of injectivity is real and depends on the rank only (R38), so p\_W = q^(−mk) Σ φ\_r A\_r, and cutting the sum at j is exact when A\_r = 0 for r > j. *The example.* Let T = A₀ + R with R uniform on the matrices that vanish on U₀. The coefficient at C is a character of A₀ times the indicator that C is orthogonal to all those matrices, that is that the row space of C lies in U₀. So the law has no mass above rank dim U₀.

**R75.** Given J\_(i−1) = J, the image J\_i depends on the i-th seed alone, which is independent of the earlier seeds; so the J\_i form a Markov chain. By R71, with B the functionals that vanish on I, Pr\[J\_i ⊆ I given J\] = q^(−ρ\_i(J, I)), and Möbius inversion on the subspaces of the i-th space gives the law of J\_i, as in R58. *Vector.* For y ≠ 0 the image of y under a uniform member is uniform on the image E(y) of the evaluation at y, of dimension ρ\_i(y). So f\_i(y) is the mean of f\_(i+1) over E(y).

## R76 to R79, the third set of additions of 13 December 2026

**R76.** Let p be the dimension of Θ. Let f send θ to the values of a basis of U\_i, and g send θ to the values of a basis of U\_i + V\_i. Both maps are linear and onto. A history is a value of f, and q^(p − dim U\_i) parameters have it (Lean: fiber\_card\_eq\_ker\_card). A history together with a next output determines the values on U\_i + V\_i and is determined by them; when the two agree on U\_i ∩ V\_i this is a value of g, with q^(p − dim(U\_i + V\_i)) parameters, and otherwise no parameter has it. The quotient of the two counts is q^(−δ\_i), because dim(U\_i + V\_i) − dim U\_i = dim V\_i − ω\_i. For a fresh parameter the values of a basis of V\_i are uniform, so each output has probability q^(−dim V\_i). *Feasible outputs and laws.* The feasible outputs are the q^(δ\_i) outputs that agree with the history on U\_i ∩ V\_i. Two histories have the same set of feasible outputs exactly when they agree on U\_i ∩ V\_i, and their values there take q^(ω\_i) forms. *Adaptive schedules.* If V\_i is a function of the outputs so far, conditioning on the history fixes it, and the count above is unchanged. Multiplying the conditional probabilities along a path gives q^(−Σδ\_i). *Order.* For a fixed schedule the δ\_i telescope to dim Σ V\_i, whatever the order, so the sum of the ω\_i is Σ dim V\_i − dim Σ V\_i. *Information.* A variable that is uniform on q^d values has entropy d to base q. The next output, the next output given a history, and the history are of this kind with d = dim V\_i, δ\_i and dim U\_i.

**R77.** Reading T\_θ on A reads the functionals θ ↦ y(T\_θ a), which span E(A). Since E(A + B) = E(A) + E(B), the overlap is dim E(A) + dim E(B) − dim(E(A) + E(B)), and E(A ∩ B) lies in E(A) ∩ E(B), which is the proof of R56. *Information.* To base q the restriction to a subspace C has entropy ρ(C). The pair of restrictions to A and to B is the restriction to A + B, and the restriction to A ∩ B is a function of each of them. So their mutual information given the restriction to A ∩ B is ρ(A) + ρ(B) − ρ(A + B) − ρ(A ∩ B). For all m × n matrices ρ(C) = m·dim C, which is modular. *Kill events.* R1 for A, B and A + B. *Conditioning.* The parameters with a given restriction to A form a coset θ₀ + K, with K the kill set of A, and T\_(θ₀+κ) = T\_θ₀ + T\_κ. The maps T\_κ on B, for κ in K, form a space L of dimension ρ(A + B) − ρ(A), because the kill set of A + B has that codimension in K. The restriction to B is uniform on the coset T\_θ₀ + L. All restrictions to B form a space of dimension ρ(B), which has q^(ρ(B) − dim L) = q^(ω(A,B)) cosets of L, and each occurs. *Shared and fresh seeds.* By R62 the stack with seeds A\_j θ kills U with probability q to minus dim Σ A\_j\*E\_j(U). With independent parameters the sketches are independent and the probabilities q to minus dim A\_j\*E\_j(U) multiply. For a Krylov sketch the i-th row sZ^i reads the functionals s ↦ sZ^i u, u in U, that is the space Z^i U, and the span of the first i rows is D\_i(U); R76 gives the product. *Diminishing returns.* D\_(i+1)(U) = D\_i(U) + Z·D\_i(U), and Z·D\_(i−1)(U) lies in D\_i(U). So Z induces a map from D\_i(U)/D\_(i−1)(U) to D\_(i+1)(U)/D\_i(U), and it is onto. Hence δ\_i ≤ δ\_(i−1). *Toeplitz seeds.* For the matrix S with entries t\_(i+j), output i on the input u reads the functional of the seed with coefficient vector x^i·u, the input shifted i places. For two inputs the overlap is 2k minus the dimension of the span of the x^i u\_l with i < k, that is the dimension of the space of pairs (f₁, f₂) of degree below k with f₁u₁ + f₂u₂ = 0. These pairs are the c·(u₂/g, −u₁/g) with deg c < k − max(deg u₁/g, deg u₂/g).

**R76 and R77, further steps.** *Distance.* For a fixed schedule the joint output is uniform on a set of q^D values among the q^S possible ones, with D = dim Σ V\_i and S = Σ dim V\_i. Its distance from the uniform law on all q^S values is 1 − q^(D−S). *Conditional kills.* Apply R76 with U\_i = E(A) and V\_i = E(V). The output 0 is feasible when the history vanishes on E(A) ∩ E(V), and then it has probability q to minus (ρ(A + V) − ρ(A)), which is q^(ω(A,V) − ρ(V)). For a map with a kernel of dimension δ on B, the sum of (−1)^(dim V)·q^(C(dim V, 2)) over the subspaces V of that kernel is 1 for δ = 0 and 0 for δ ≥ 1, by the q-binomial theorem. Taking expectations under any law of the member, the conditional one included, gives the probability that B is preserved. *At most one new constraint.* Suppose dim(U + ZU) ≤ dim U + 1. Put U⁰ = U and U^(j+1) = {u in U^j : Zu in U^j}. Then U¹ is the kernel of the map U → (U + ZU)/U induced by Z, and for j ≥ 1 the space U^(j+1) is the kernel of the map U^j → U^(j−1)/U^j induced by Z. Each target has dimension at most 1, by induction, so each step lowers the dimension by at most 1. The chain stops at the largest Z-invariant subspace W of U, after r = dim U − dim W steps. For u in U^j outside U^(j+1) the image Zu lies in U^(j−1) outside U^j. Take c in U^(r−1) outside W. Then Z^i c lies in U^(r−1−i) outside U^(r−i) for i < r, so c, Zc, …, Z^(r−1)c are independent modulo W, and U = W + span(c, …, Z^(r−1)c). Conversely, for U of this form U + ZU = U + span(Z^r c). *Windows.* Let χ be irreducible, so that the only Z-invariant subspaces are 0 and the whole space, and let m ≥ 2 and m + d ≤ n. If δ\_i = 0 for some i ≥ 1, then D\_i(U) is invariant and nonzero, hence the whole space. So dim D\_m(U) ≥ min(n, m + d − 1). If dim D\_m(U) = m + d − 1, which is below n, then D\_m(U) is not the whole space, the m − 1 increments δ\_1, …, δ\_(m−1) are all at least 1 and add up to m − 1, and so δ\_1 = 1. By the previous step U = W + span(c, …, Z^(r−1)c) with W invariant; W is not the whole space, so W = 0 and U = span(c, …, Z^(d−1)c). Conversely D\_m of this span is span(c, …, Z^(m+d−2)c), of dimension m + d − 1. *Count.* Use the identification of R72, in which F\_q^n is the field 𝔸 = F\_q\[t\]/(χ) and the span for c is c·B with B = span(1, t, …, t^(d−1)), d < n. If c·B = c′·B then x = c′/c maps B onto itself. The elements of 𝔸 with xB ⊆ B form a subfield H, and B is a vector space over H that contains 1, t, …, t^(d−1). If H were larger than F\_q, B would contain H + Ht + … + Ht^(d−1), whose dimension over F\_q is above d. So x lies in F\_q, and the Krylov subspaces of dimension d correspond to the (q^n − 1)/(q − 1) classes of nonzero c modulo scalars.

**R77, adaptive inputs and orbits.** Both are R76 for an adaptive schedule. The space read at a step is E(v), for the input v of that step, and the span of the spaces read along a path is E(A), with A the span of the inputs on that path. So a transcript has probability q^(−ρ(A)). The parameters with this transcript are the solutions of a consistent linear system whose homogeneous part says that the member vanishes on A, so they form a coset of the kill set of A. For the orbit the inputs are x\_0, …, x\_(r−1). For all n × n matrices ρ(X) = n·dim X, which is nr while x\_0, …, x\_(r−1) are independent, and independent uniform vectors x\_1, …, x\_r have probability q^(−nr). If x\_i is a combination Σ c\_j x\_j of its predecessors, then x\_(i+1) = Σ c\_j x\_(j+1) by linearity. For a Krylov sketch with m rows, ρ(span(u, Zu)) − ρ(span(u)) = dim D\_(m+1)(u) − dim D\_m(u). This is an increment of a line, and it is at most 1 because the increments never increase and the first one is 1.

**R78.** For a trajectory γ = (x\_1, …, x\_r) let V\_i(γ) be the space read at step i. It depends on x\_1, …, x\_(i−1) only. *Fresh.* With independent parameters the i-th output is, given the earlier ones, the value of a basis of V\_i at a new uniform parameter. So it is uniform on q^(dim V\_i) values, and P\_fresh(γ) = Π q^(−dim V\_i). *Shared.* By R76, P\_shared(γ) = Π q^(−δ\_i) if γ is feasible and 0 otherwise. The quotient is q to the sum of dim V\_i − δ\_i = ω\_i. Summing over the trajectories of E gives P\_shared(E), and dividing by P\_fresh(E) gives the conditional form. *Weights.* E = all trajectories gives the mean 1. Summing P\_fresh(γ) = q^(−Ω(γ))·P\_shared(γ) over the feasible γ with Ω = t gives the identity, and over those with Ω ≥ t the bound. *Distances.* On F the shared probability is at least the fresh one, because Ω ≥ 0, and off F it is 0. So the total variation distance is the sum of P\_shared − P\_fresh over F, which is 1 − P\_fresh(F). The relative entropy is the shared mean of the logarithm of the density to base q, which is Ω. The fresh mean of the squared density is the shared mean of the density. *Bounds.* Replace q^Ω on E ∩ F by its extremes. *Conditioning.* P\_fresh(γ | F) = P\_fresh(γ)/P\_fresh(F). It equals q^(Ω(γ))·P\_fresh(γ) for every feasible γ exactly when q^Ω is the constant 1/P\_fresh(F) on F. *In a family.* In the orbit of R77 step i reads E(x\_i), of dimension ρ(x\_i). So P\_fresh(γ) = Π q^(−ρ(x\_i)) for the trajectories in which every x\_(i+1) is a value of θ ↦ T\_θ x\_i, and 0 for the others, and P\_shared(γ) = q^(−ρ(X)) on F by R77.

**R79.** *The scalar family.* The group of nonzero elements of F\_q is cyclic of order q − 1. So a^k = 1 has gcd(k, q − 1) solutions, a^k = y has as many when y is a nonzero k-th power and none when y is nonzero and not a k-th power, and a^k = 0 only for a = 0. With fresh parameters x\_k = a\_1⋯a\_k. It is nonzero exactly when every a\_i is, which has probability (1 − 1/q)^k, and then it is uniform on the nonzero elements, because a product of independent uniform elements of a finite group is uniform. *The algebra.* 𝔸 is the product of the local rings R\_i = F\_q\[t\]/(f\_i^(e\_i)), and a solution of a^k = 1 is a tuple of solutions. Write d, e for d\_i, e\_i. The residue field K of R\_i has q^d elements, and R\_i contains a copy of K because f\_i is separable. So R\_i = K\[z\]/(z^e), and its units are the products of a nonzero element of K and an element of 1 + m, with m the maximal ideal. The nonzero elements of K contribute gcd(k, q^d − 1) solutions. The group 1 + m is a p-group, so with k = p^v·k′ and p not dividing k′, an element h of it satisfies h^k = 1 exactly when h^(p^v) = 1. For h = 1 + y this says y^(p^v) = 0, that is y lies in m^c with c = ⌈e/p^v⌉, and m^c has q^(d(e−c)) elements. The units of 𝔸 number Π (q^(d\_i) − 1)·q^(d\_i(e\_i−1)) = q^n Π (1 − q^(−d\_i)). A product a\_1⋯a\_k equals 1 only if every factor is a unit. That has probability (u/q^n)^k, and then the product is uniform on the units. *All matrices.* By R77 an orbit x\_0, …, x\_j with x\_0, …, x\_(j−1) independent has probability q^(−nj). The order polynomial is μ = t^j − Σ c\_i t^i exactly when x\_0, …, x\_(j−1) are independent and x\_j = Σ c\_i x\_i. There are Π over i from 1 to j − 1 of (q^n − q^i) choices of x\_1, …, x\_(j−1), and x\_j is then determined. So the probability is q^(−nj)·Π (q^n − q^i) = w\_j. Finally g(T)x\_0 = 0 exactly when the order polynomial divides g, and T^k x\_0 = 0 exactly when it is one of t, t², …, t^k. *Fresh.* If ρ(x) = n the values of θ ↦ T\_θ x fill the space, and T\_θ x is uniform by R1. So the fresh chain goes from a nonzero vector to a uniform vector and stays at 0. It is at x\_0 after k steps exactly when the first k − 1 points are nonzero and the last is x\_0, with probability (1 − 1/Q)^(k−1)/Q. *The gap at k = 2.* Over any field t² − 1 has gcd(2, q − 1) monic divisors of degree 1 and one of degree 2, and gcd(2, Q − 1) = gcd(2, q − 1). So for n ≥ 2 the value for matrices exceeds the value for the field by w\_2 = (1 − q^(1−n))/Q.
