# AARD known values

> **Repository copy** of the file compiled on 8 December 2026, reproduced unchanged. A note at the end, dated 15 December 2026, names the source of list C and records the formal proofs posted since. It is not part of the file of 8 December.

Statements only, without proofs or discussion, for use as a fixed list of what may be taken as given.
Compiled on 8 December 2026 from version 9 of *Random Krylov matrices of a nonderogatory matrix: independent
minors and rank preservation* and from the archive of formal statements supplied to the author.

**The three lists do not have the same standing, and anything derived from this file should say which list it
used.**

- **A. Established in the proof.** Proved in the paper; some parts also machine-checked in Lean 4 (marked).
- **B. Cited from the literature.** Published statements that the proof uses or compares with. Each is marked
  with how it was read: in full, in part, or at second hand.
- **C. Assumed.** Statements taken as true on instruction. None is proved in the paper, and their proofs are
  not in the archive. A result that uses anything from list C is conditional and should be marked so.

## Notation for list A

- $\mathbb{F}$ is a field, $\mathbb{F}_q$ the field with $q$ elements; $Z$ is an $n\times n$ matrix, a *seed* $s$ a row
  vector, an *input* $x$ a column vector.
- $O_m(Z,s)$ is the Krylov matrix with rows $s, sZ, \dots, sZ^{m-1}$ (the *sketch*); its output on $x$ is
  $a_i = sZ^ix$.
- $\mu_x$ is the minimal polynomial of $x$ under $Z$ and $d_x$ its degree. $Z$ is *nonderogatory* if its minimal
  polynomial has degree $n$ (equivalently, it has a cyclic row vector); $\chi$ is its characteristic polynomial.
- $[M]_J$ is the minor of a $k\times n$ matrix $M$ on the set $J$ of $k$ columns; a subspace $W$ of dimension $k$
  is given by an $n\times k$ matrix $B_W$ of basis columns.
- $\Phi_q(h)$ is the number of residues modulo $h$ coprime to $h$. A *uniform* seed is uniform on
  $\mathbb{F}_q^n$ and independent of everything else.
- $C_g$ is the companion matrix of the monic polynomial $g$; for $Z = C_g^{T}$ the matrix $O_n(Z,s)^{T}$ is the
  matrix $M_h$ of multiplication by a polynomial $h$ modulo $g$.
- In results 23 to 26 and 33 to 36: $g$ is irreducible of degree $n$ over $\mathbb{F}_q$,
  $K = \mathbb{F}_q[t]/(g)$, and $A$ is an $n\times n$ matrix of rank $r$ with column space $C$ and null space $N$.
  A multiplier $P$ *fails* on $A$ if $\operatorname{rank}((AP)^2) < \operatorname{rank} A$.
  $\phi(q) = \prod_{j\ge1}(1-q^{-j})$ and
  $\kappa(q,n,r) = 1 - \prod_{j=1}^{r}(1-q^{-j}) \big/ \prod_{j=n-r+1}^{n}(1-q^{-j})$.
- *Algorithm* $\mathcal S$ (results 26, 33, 36): draw a nonzero $h\in K$ and let $B = AM_h$; apply Wiedemann's method to
  $B$ and $b$ in rounds, each computing the minimal polynomial $f$ of a projected sequence and replacing the current
  vector $c$ by $f(B)c$; discard $h$ and draw another when $f(0)=0$; when $c=0$ return $x = M_hy$ for the accumulated $y$.
- Other symbols are defined in the proof at the result where they first occur. A statement that cannot be read
  without them should be read there.

## A. Established in the proof (version 9)

Thirty-six results, with the wording of the proof. The words after the title give the status the proof assigns (known, elementary, extension, not located). "Lean" says what part has a machine-checked proof; where it is absent the evidence is the written proof and the test files. References "[ref. n]" are to the bibliography of the proof.

### A1. Proposition 1 — Separation law; known

*Lean: (i) as a count, and (ii).*

Let $s$ be uniform on $\mathbb{F}_q^n$ and let $x$ be fixed.

- **(i)** The output $(a_0,\dots,a_{m-1})$ is uniform on a subspace of dimension $\min(m,d_x)$. In particular the probability that $O_m(Z,s) x=0$ is $q^{-\min(m,d_x)}$.

- **(ii)** If every irreducible factor of the characteristic polynomial of $Z$ has degree at least $m$, then every nonzero input has $d_x\ge m$. With $m$ rows, every nonzero input is sent to zero with probability exactly $q^{-m}$, and any two distinct inputs collide with probability exactly $q^{-m}$.

### A2. Proposition 2 — Generating function and readout law; known

*Lean: no.*

Fix $Z$ and $x$, write $d=d_x$ and $\mu_x=\sum_{j=0}^{d}\mu_jt^j$. For a seed $s$ put

$$ v_j=\sum_{i=0}^{d-j-1}\mu_{i+j+1} a_i\quad(0\le j<d),\qquad v=\sum_{j<d}v_jt^j. $$

- **(1)** $\sum_{i\ge0}a_iz^{-i-1}=v(z)/\mu_x(z)$ as formal series in $1/z$.

- **(2)** If $\mathbb{F}=\mathbb{F}_q$ and $s$ is uniform, then $v$ is uniform on the polynomials of degree below $d$.

- **(3)** For $m\le d$: $a_0=\dots=a_{m-1}=0$ exactly when $\deg v<d-m$.

- **(4)** The minimal polynomial $\mu_a$ of the sequence $a$ is $\mu_x/\gcd(v,\mu_x)$.

- **(5)** If $\mathbb{F}=\mathbb{F}_q$ and $s$ is uniform, then $\Pr[\mu_a=h]=\Phi_q(h)/q^{d}$ for every monic divisor $h$ of $\mu_x$. In particular $\Pr[\mu_a=\mu_x]=\prod_p(1-q^{-\deg p})$, the product over the distinct irreducible factors of $\mu_x$.

- **(6)** The terms $a_0,\dots,a_{2d-1}$ determine $\mu_a$.

### A3. Corollary 3 — Readout bounds; known or immediate

*Lean: no.*

Let $\mathbb{F}=\mathbb{F}_q$ and $s$ uniform.

- **(1)** If every irreducible factor of $\mu_x$ has degree at least $m$, then $\Pr[\mu_a=\mu_x]\ge1-(d_x/m) q^{-m}$.

- **(2)** For a monic $g$ of degree $n$ let $\alpha(g)=\Phi_q(g)/q^n$, the value of $\Pr[\mu_a=\mu_x]$ when $\mu_x=g$. The mean of $\alpha(g)$ over all monic $g$ of degree $n$ is exactly $1-1/q$.

### A4. Theorem 4 — Independent minors; extension

*Lean: yes (second proof).*

Let $Z$ be nonderogatory, let $1\le k\le n$, and let the seed entries $s_1,\dots,s_n$ be indeterminates. The $\binom nk$ maximal minors $[O_k(Z,s)]_{J}$ of the $k\times n$ matrix $O_k(Z,s)$ are linearly independent over $\mathbb{F}$.

### A5. Theorem 5 — Criterion; (i) extension, (ii) elementary

*Lean: yes, both items.*

- **(i)** Let $Z$ be nonderogatory and let $W$ be a subspace of dimension $k$. Then $\det\bigl(O_k(Z,s) B_W\bigr)$ is a nonzero polynomial in the seed entries, homogeneous of degree $k$. If the seed entries are drawn independently and uniformly from a finite set $S\subseteq\mathbb{F}$, the sketch $O_k(Z,s)$ is injective on $W$ with probability at least $1-k/|S|$.

- **(ii)** Let the minimal polynomial of $Z$ have degree $d<n$. Then for every $n\times(d+1)$ matrix $B$ and every seed $s$, $\det\bigl(O_{d+1}(Z,s) B\bigr)=0$. So no seed makes the sketch injective on any subspace of dimension $d+1$.

Hence the following are equivalent: $Z$ is nonderogatory; for every $k\le n$ and every subspace $W$ of dimension $k$ some seed, over $\mathbb{F}$ or an extension, makes $O_k(Z,s)$ injective on $W$.

### A6. Theorem 6 — Two-sided; extension of [ref. 1]

*Lean: yes.*

Let $Z$ and $Z'$ be nonderogatory, let $A$ be an $n\times n$ matrix of rank at least $r$, and let $S$ be a finite subset of $\mathbb{F}$. Draw the entries of $s$ and $s'$ independently and uniformly from $S$. Then the leading principal minors of orders $1,\dots,r$ of $O_n(Z,s) A O_n(Z',s')^{T}$ are all nonzero with probability at least $1-r(r+1)/|S|$.

### A7. Theorem 7 — Counting bound; elementary

*Lean: (i) and (iii); (ii) without the regrouping by divisors.*

Let $Z$ be any $n\times n$ matrix over $\mathbb{F}_q$, $W$ a subspace of dimension $k$ and $s$ a uniform seed.

- **(i)** $\Pr\bigl[\det\bigl(O_k(Z,s) B_W\bigr)=0\bigr]\le\beta_k(Z)$.

- **(ii)** If $Z$ is nonderogatory with characteristic polynomial $\chi$, then $\dim\ker c(Z)=\deg\gcd(c,\chi)$ for every $c$, and

$$ \beta_k(Z) \le B_k(\chi):=\sum_{\gamma}\frac{1-q^{\deg\gamma-k}}{q-1}, $$

the sum over the monic divisors $\gamma$ of $\chi$ of degree below $k$.

- **(iii)** If every irreducible factor of the characteristic polynomial of $Z$ has degree at least $k$, then

$$ \beta_k(Z)=\frac{1-q^{-k}}{q-1}<\frac1{q-1}. $$

### A8. Theorem 8 — Two-sided counting bound; not located

*Lean: first bound of (i), and (ii).*

Let $Z$ and $Z'$ be any $n\times n$ matrices over $\mathbb{F}_q$, let $A$ be an $n\times n$ matrix, and let $s,s'$ be independent uniform seeds. Write $P_i$ for the leading principal minor of order $i$ of $O_n(Z,s) A O_n(Z',s')^{T}$.

- **(i)** If $A$ has rank at least $i$, then $\Pr[P_i=0]\le\beta_i(Z)+\beta_i(Z')$. If $Z$ and $Z'$ are nonderogatory, then also $\Pr[P_i=0]\le2i/q$.

- **(ii)** Suppose that no irreducible factor of the characteristic polynomial of $Z$ or of $Z'$ has degree below $r$, and that $A$ has rank at least $r$. Then each minor $P_i$ with $i\le r$, in particular the minor of order $r$ alone, satisfies

$$ \Pr[P_i=0] \le \frac{2 (1-q^{-i})}{q-1} < \frac2{q-1}, $$

a bound that does not depend on $r$ or $n$; and $P_1,\dots,P_r$ are all nonzero with probability at least $1-2r/(q-1)$.

### A9. Proposition 9 — Exact benchmark; known

*Lean: no.*

Let $a_0,\dots,a_{2r-2}$ be independent and uniform on $\mathbb{F}_q$, and let $H_j$ be the $j\times j$ matrix with entries $a_{u+v}$, $0\le u,v<j$. Then

$$ \Pr[ \det H_j\ne0 \text{for all } j=1,\dots,r ]=(1-1/q)^r. $$

### A10. Proposition 10 — Exact injectivity; elementary

*Lean: yes.*

Let $Z$ be any $n\times n$ matrix over $\mathbb{F}_q$, $W$ a subspace of inputs and $s$ a uniform seed. For a subspace $U$ let $D_m(U)$ be the dimension of $\sum_{j<m}Z^jU$. Then

$$ \Pr[ O_m(Z,s)\text{ is injective on }W ]=\sum_{U\subseteq W}(-1)^{\dim U} q^{\binom{\dim U}{2}} q^{-D_m(U)}, $$

the sum over all subspaces $U$ of $W$.

### A11. Proposition 11 — The law modulo $N$; elementary

*Lean: no.*

Let $Z$ and $x$ have entries in $\mathbb{Z}/N$, and let $s$ be uniform on $(\mathbb{Z}/N)^n$. Let $K$ be an $n\times m$ integer matrix whose columns reduce to $x,Zx,\dots,Z^{m-1}x$ modulo $N$, with invariant factors $\sigma_1,\sigma_2,\dots$ (zero beyond the rank). The output is uniform on a subgroup of $(\mathbb{Z}/N)^m$, and

$$ \Pr[ O_m(Z,s) x=0 ]=\prod_{i=1}^{\min(n,m)}\frac{\gcd(\sigma_i,N)}{N}. $$

### A12. Proposition 12 — Repeated blocks; (1) known, (2) elementary

*Lean: (1) for at most m rows, and (2).*

Let $p$ be irreducible of degree $m$ over $\mathbb{F}_q$ and let $Z$ be a matrix with $p(Z)=0$, for instance a direct sum of copies of the companion matrix of $p$. Let $s$ be uniform.

- **(1)** Every nonzero $x$ has $\mu_x=p$, and with $\rho$ rows it is sent to zero with probability exactly $q^{-\min(\rho,m)}$.

- **(2)** For every seed and every subspace $W$ of dimension $m+1$, the sketch $O_{m+1}(Z,s)$ is not injective on $W$.

### A13. Corollary 13 — Companion matrices

*Lean: items (1) for ρ ≤ m and (3).*

Let $g$ be monic of degree $n$ over $\mathbb{F}_q$ with every irreducible factor of degree at least $m$, let $Z=C_g^{T}$, and let seeds be uniform.

- **(1)** With $\rho$ rows, every nonzero input is sent to zero with probability exactly $q^{-\min(\rho,d_x)}$, which is at most $q^{-\min(\rho,m)}$ and equals $q^{-\rho}$ for $\rho\le m$.

- **(2)** With $2n$ rows, one seed recovers the minimal polynomial of any input: $\Pr[\mu_a=\mu_x]\ge1-(n/m) q^{-m}$, and $a_0,\dots,a_{2n-1}$ determine $\mu_a$.

- **(3)** With $Z$ on both sides and any $A$ of rank at least $r$, where $r\le m$, all leading minors of orders $1,\dots,r$ of $O_n(Z,s) A O_n(Z,s')^{T}$ are nonzero with probability at least $1-2r/(q-1)$. For any $g$ of positive degree over any field, and seed entries drawn from a finite set $S$, they are all nonzero with probability at least $1-r(r+1)/|S|$.

### A14. Corollary 14 — Binomial moduli

*Lean: no.*

Let $f\in\mathbb{F}_q$, $g=t^n-f$ and $Z=C_g^{T}$.

- **(i)** For every $f$, Theorems 5(i) and 6 hold for $Z$.

- **(ii)** If every irreducible factor of $t^n-f$ has degree at least $m$, then Theorem 7(iii) holds for $k\le m$ and Theorem 8(ii) for $r\le m$, with $Z$ on both sides. In particular they hold for all $k,r\le n$ when $t^n-f$ is irreducible. For $n\ge2$ and $f\ne0$ this is the case exactly when every prime factor of $n$ divides the multiplicative order $e$ of $f$ and does not divide $(q-1)/e$, and in addition $q\equiv1\pmod4$ if $4$ divides $n$.

- **(iii)** For $f=1$ and for $f=0$ the polynomial has the factor $t-1$ or $t$, so the hypothesis of (ii) fails for every $m\ge2$.

### A15. Corollary 15 — Rank and recovery from two sketches

*Lean: no.*

Let $Z$ and $Z'$ be $n\times n$ matrices over $\mathbb{F}_q$ whose characteristic polynomials have no irreducible factor of degree below $k$; for instance $Z=Z'=C_g^{T}$ with $g$ irreducible. Let $A$ be an $n\times n$ matrix over $\mathbb{F}_q$ of rank $r$, let $s,s'$ be independent uniform seeds, and put $L=O_k(Z,s)$ and $R=O_k(Z',s')^{T}$. The two *sketches* of $A$ are $LA$ and $AR$; they hold $2kn$ field elements, and $LAR$ is computed from either.

- **(i)** $\operatorname{rank}(LAR)\le\min(r,k)$ for all seeds, and $\operatorname{rank}(LAR)=\min(r,k)$ with probability more than $1-2/(q-1)$.

- **(ii)** Suppose that $r\le k$ and $\operatorname{rank}(LAR)=r$. Let $I$ and $J$ be sets of $r$ rows and $r$ columns on which $LAR$ has a nonsingular submatrix, and let $L_I$ and $R_J$ consist of those rows of $L$ and those columns of $R$. Then

$$ A=(AR_J) (L_IAR_J)^{-1} (L_IA). $$

- **(iii)** For $t$ independent pairs of seeds, the largest of the ranks of $LAR$ is $\min(r,k)$ with probability more than $1-\bigl(2/(q-1)\bigr)^{t}$.

- **(iv)** (More rows than the rank.) Let $r\le k$. Then $\operatorname{rank}(LAR)=r$ exactly when $\operatorname{rank}(LA)=r$ and $\operatorname{rank}(AR)=r$. These two events are independent, and each fails with probability at most

$$ e=\frac{(q^r-1) q^{-k}}{q-1}<\frac{q^{ r-k}}{q-1}. $$

So an attempt with $k=r+j$ rows and columns fails with probability at most $1-(1-e)^2<2q^{-j}/(q-1)$, for every $q\ge2$.

- **(v)** (A check.) Let $\rho=\operatorname{rank}(LAR)$, let $I$ and $J$ be sets of $\rho$ rows and columns on which $LAR$ has a nonsingular submatrix, and put $\hat A=(AR_J)(L_IAR_J)^{-1}(L_IA)$, or $\hat A=0$ if $\rho=0$. Then $\hat A=A$ exactly when $\rho=r$. Moreover $L\hat A=LA$ and $\hat AR=AR$ both hold exactly when $\operatorname{rank}(LA)=\operatorname{rank}(AR)=\rho$. So for $r\le k$ an attempt fails and passes this check with probability at most $e^2<q^{2(r-k)}/(q-1)^2$.

- **(vi)** (A probe.) If $\hat A\ne A$ and $v$ is a uniform vector that is independent of the seeds, then $\hat Av=Av$ with probability $q^{-\operatorname{rank}(A-\hat A)}\le1/q$.

### A16. Theorem 16 — Seeds on a curve; extension

*Lean: no.*

Let $\gamma$, $u$ and $s(\alpha)$ be as above.

- **(i)** Let $Z$ be nonderogatory and $W$ a subspace of dimension $k$. Then $\det\bigl(O_k(Z,s(\alpha)) B_W\bigr)$ is a nonzero polynomial in $\alpha$ of degree at most $k(n-1)$. So $O_k(Z,s(\alpha))$ is injective on $W$ for all but at most $k(n-1)$ values of $\alpha$, and for $\alpha$ uniform on a finite set $S\subseteq\mathbb{F}$ with probability at least $1-k(n-1)/|S|$.

- **(ii)** Let $Z$ and $Z'$ be nonderogatory, with seeds $s(\alpha)$ and $s'(\beta)$, and let $A$ be an $n\times n$ matrix of rank at least $r$. For $\alpha$ and $\beta$ independent and uniform on $S$, the leading principal minors of orders $1,\dots,r$ of $O_n(Z,s(\alpha)) A O_n(Z',s'(\beta))^{T}$ are all nonzero with probability at least $1-r(r+1)(n-1)/|S|$.

### A17. Corollary 17 — A deterministic family

*Lean: no.*

Let $\gamma$, $u$ and $s(\alpha)$ be as above.

- **(i)** Let $Z$ be nonderogatory and let $T\subseteq\mathbb{F}$ have more than $k(n-1)$ elements. For every subspace $W$ of dimension $k$, the sketch $O_k(Z,s(\alpha))$ is injective on $W$ for all but at most $k(n-1)$ of the $\alpha\in T$, and so for at least one. In the terms of [ref. 29, Definition 2.4], the matrices $O_k(Z,s(\alpha))$, $\alpha\in T$, form a weak $(k,k(n-1))$-lossless rank condenser.

- **(ii)** Let $Z$ and $Z'$ be nonderogatory, put $d=(n-1) r(r+1)/2$, and let $T,T'\subseteq\mathbb{F}$ have more than $d$ elements each. For every $A$ of rank at least $r$ there is a pair $(\alpha,\beta)\in T\times T'$ for which the leading principal minors of orders $1,\dots,r$ of $O_n(Z,s(\alpha)) A O_n(Z',s'(\beta))^{T}$ are all nonzero.

### A18. Corollary 18 — Few small divisors; the circulant

*Lean: no.*

Let $Z$ be nonderogatory over $\mathbb{F}_q$ with characteristic polynomial $\chi$, and let $D_k(\chi)$ be the number of monic divisors of $\chi$ of degree below $k$.

- **(i)** For every subspace $W$ of dimension $k$, $\Pr[\det(O_k(Z,s)B_W)=0]\le B_k(\chi)<D_k(\chi)/(q-1)$. For nonderogatory $Z$ and $Z'$ with characteristic polynomials $\chi$ and $\chi'$ and $A$ of rank at least $i$, $\Pr[P_i=0]<\bigl(D_i(\chi)+D_i(\chi')\bigr)/(q-1)$.

- **(ii)** Let $n\ge2$ be coprime to $q$, $g=t^n-1$ and $Z=C_g^{T}$, so that $O_n(Z,s)^{T}$ is the circulant matrix with first column $s^{T}$. Let $m$ be the least of the multiplicative orders of $q$ modulo the prime factors of $n$. Then for $2\le k\le m$,

$$ \beta_k(Z)=\frac{2-q^{-1}-q^{1-k}}{q-1}<\frac2{q-1}. $$

So with $Z$ on both sides and $A$ of rank at least $r$, where $r\le m$, each $P_i$ with $i\le r$ vanishes with probability less than $4/(q-1)$, and $P_1,\dots,P_r$ are all nonzero with probability more than $1-4r/(q-1)$. If $n$ is prime and $q$ is a primitive root modulo $n$, then $m=n-1$.

### A19. Theorem 19 — Nonsingular seeds; not located

*Lean: no.*

Let $Z$ be nonderogatory over $\mathbb{F}_q$ with characteristic polynomial $\chi$, let $1\le k\le n$, and let $W$ be a subspace of dimension $k$.

- **(i)** The nonsingular seeds $s$ for which $O_k(Z,s)$ is not injective on $W$ number at most $(q^k-1)(q^{n-k}-1)/(q-1)$, which is less than $q^n/(q-1)$.

- **(ii)** For a uniform seed,

$$ \Pr\bigl[\det\bigl(O_k(Z,s) B_W\bigr)=0\bigr] \le \nu(\chi)+\frac{(q^k-1)(q^{n-k}-1)}{(q-1) q^n} < \nu(\chi)+\frac1{q-1}. $$

- **(iii)** (The shift.) Let $\chi=t^n$ and $j=\min(k,n-k)$. The nonsingular seeds that fail on $W$ number at most $q^{n-1}(1-q^{-j})$. So a uniform seed fails with probability at most $2/q-q^{-1-j}<2/q$, and a seed that is uniform on the nonsingular seeds fails with probability at most

$$ \frac{1-q^{-j}}{q-1}=q^{-1}+q^{-2}+\dots+q^{-j}<\frac1{q-1}. $$

For $Z=C_{t^n}^{T}$ the second case includes a seed with first entry $1$ and uniform other entries, for which $O_n(Z,s)$ is a random unit triangular Toeplitz matrix.

- **(iv)** (Duality.) Let $k<n$. There is a subspace $W^\dagger$ of dimension $n-k$ such that $h\mapsto h^{-1}$ is a bijection from the units $h$ of $R$ for which $O_k(Z,\varphi(h))$ fails on $W$ to those for which $O_{n-k}(Z,\varphi(h))$ fails on $W^\dagger$.

### A20. Theorem 20 — Two sides; not located

*Lean: no.*

Let $Z$ and $Z'$ be nonderogatory over $\mathbb{F}_q$ with characteristic polynomials $\chi$ and $\chi'$, let $A$ have rank at least $i$, and let $s,s'$ be independent seeds. Put

$$ \varepsilon_i(Z)=\min\Bigl(\beta_i(Z), \nu(\chi)+\frac{(q^i-1)(q^{n-i}-1)}{(q-1) q^n}\Bigr). $$

- **(i)** For uniform seeds, $\Pr[P_i=0]\le\varepsilon_i(Z)+\varepsilon_i(Z')<2/(q-1)+\nu(\chi)+\nu(\chi')$, whatever $i$ and $n$.

- **(ii)** (Triangular Toeplitz matrices with uniform first rows.) Let $Z=Z'=C_{t^n}^{T}$ and let the seeds be uniform. Then $\Pr[P_i=0]<4/q$ for every $i$. If $A$ has rank at least $r$, then $P_1,\dots,P_r$ are all nonzero with probability more than $1-(4r-2)/q$.

- **(iii)** (Unit triangular Toeplitz matrices.) Let $Z=Z'=C_{t^n}^{T}$ and let each seed have first entry $1$ and independent uniform other entries. Then $\Pr[P_i=0]\le2 (1-q^{-j})/(q-1)<2/(q-1)$ with $j=\min(i,n-i)$. If $A$ has rank at least $r$, then $P_1,\dots,P_r$ are all nonzero with probability more than $1-2r/(q-1)$.

### A21. Proposition 21 — Examples; elementary

*Lean: no.*

Let $Z=C_{t^n}^{T}$ over $\mathbb{F}_q$. Row $j$ of $O_k(Z,s)$, for $0\le j<k$, consists of $j$ zeros followed by $s_1,\dots,s_{n-j}$. Let $e_1,\dots,e_n$ be the unit vectors, and let seeds be uniform unless stated otherwise.

- **(1)** Let $2\le k\le n-1$ and $W=\operatorname{span}(e_1,\dots,e_{k-1},e_n)$. Then $\det(O_k(Z,s)B_W)=\pm s_1^{ k-1}s_{n-k+1}$, which vanishes with probability exactly $2/q-1/q^2$.

- **(2)** Let $3\le k\le n-2$ and $W=\operatorname{span}(e_1,\dots,e_{k-2}, e_{k-1}+e_{k+2}, e_k+e_{k+1})$. Then $O_k(Z,s)$ fails on $W$ with probability exactly $2/q-1/q^3$, and with probability exactly $1/q+1/q^2$ if the seed has first entry $1$. For $k=2$, $n\ge4$ and $W=\operatorname{span}(e_1+e_4,e_2+e_3)$, a seed with first entry $1$ fails with probability exactly $1/q+1/q^2$.

- **(3)** Let $n\ge3$ and $A=e_1e_n^{T}+e_ne_1^{T}$, with $Z$ on both sides. Then $P_1=s_1s'_n+s_ns'_1$ and $P_2=-s_1s'_1s_{n-1}s'_{n-1}$. So $P_2\ne0$ with probability exactly $(1-1/q)^4$, and $P_1$ and $P_2$ are both nonzero with probability exactly $(1-1/q)^5$.

- **(4)** Let $J$ be the exchange matrix, with ones on the antidiagonal and zeros elsewhere, let $Z$ be on both sides, let both seeds have first entry $1$, and let $2r\le n$. Then for $A=J$ the minors $P_1,\dots,P_r$ are all nonzero with probability exactly $(1-1/q)^r$.

### A22. Corollary 22 — Jacobi–Trudi determinants

*Lean: no.*

Let $h_0=1$, let $h_m=0$ for $m<0$, and let $h_1,h_2,\dots$ be independent and uniform on $\mathbb{F}_q$. For a partition $\lambda_1\ge\dots\ge\lambda_k\ge1$ with $k$ parts,

$$ \Pr\bigl[\det\bigl(h_{\lambda_i-i+j}\bigr)_{1\le i,j\le k}=0\bigr] \le q^{-1}+q^{-2}+\dots+q^{-j},\qquad j=\min(k,\lambda_1). $$

### A23. Theorem 23 — General position; elementary

*Lean: yes, for subspaces of a finite field (identity as a count of pairs, and the bound).*

Let $C$ and $N$ be subspaces of $\mathbb{F}_q^n$ of dimensions $a$ and $b$. Then

$$ \sum_{h\ne0}\bigl(q^{\dim(M_hC \cap N)}-1\bigr)=(q^a-1)(q^b-1). $$

So at most $(q^a-1)(q^b-1)/(q-1)$ of the $q^n-1$ nonzero $h$ have $M_hC\cap N\ne0$. If $a,b\ge1$ and $a+b\le n$, the proportion of such $h$ is less than $q^{a+b-n}/(q-1)$. The same holds with $M_h^{T}=O_n(C_g^{T},s)$ in place of $M_h$.

### A24. Corollary 24 — No nilpotent blocks

*Lean: for a linear map of the field K; the passage to the proportion 1/(q−1) is not formalized.*

Let $A$ be an $n\times n$ matrix over $\mathbb{F}_q$ of rank $r$ with $0<r<n$. For all but at most $(q^r-1)(q^{n-r}-1)/(q-1)$ of the nonzero $h$, a proportion below $1/(q-1)$, the matrix $B=AM_h$ satisfies $\operatorname{rank} B^2=\operatorname{rank} B$: the space $\mathbb{F}_q^n$ is the direct sum of the column space and the null space of $B$, and the Jordan form of $B$ has no nilpotent block of size greater than $1$. The same holds for $M_hA$.

### A25. Proposition 25 — No multiplication by invertible matrices does better; elementary

*Lean: no.*

Let $P$ and $Q$ be random invertible $n\times n$ matrices over $\mathbb{F}_q$ with any joint distribution, and let $0<r<n$. Some matrix $A$ of rank $r$ has $\operatorname{rank}\bigl((QAP)^2\bigr)<r$ with probability at least

$$ \kappa(q,n,r)=1-\prod_{j=1}^{r}\bigl(1-q^{-j}\bigr)\Big/\prod_{j=n-r+1}^{n}\bigl(1-q^{-j}\bigr). $$

### A26. Theorem 26 — Singular systems and null spaces over a small field; not located

*Lean: (b) only, as a count.*

Let $q\ge3$, let $A$ be an $n\times n$ matrix over $\mathbb{F}_q$ and $b$ a vector in its column space, and put $\phi(q)=\prod_{j\ge1}(1-q^{-j})$.

- **(a)** Algorithm $\mathcal S$ returns a solution of $Ax=b$. A multiplier $h$ is discarded with probability below $1/(q-1)$, and the expected number of rounds of step 2 for one multiplier is at most $2-\ln\phi(q)<2.6$. A round uses fewer than $3n$ products by $A$, each with one multiplication in $K$, and $O(n^2)$ further operations in $\mathbb{F}_q$. The expected number of products by $A$ is at most $3n (2-\ln\phi(q)) (q-1)/(q-2)$, which is less than $16n$ for $q=3$, $11n$ for $q=4$ and $9.2n$ for $q\ge5$. The storage is that of a fixed number of vectors and of the sequence.

- **(b)** Let $v$ be a uniform vector, independent of the choices of the algorithm. Then $w=v-\mathcal S(Av)$ is uniformly distributed on the null space of $A$. This is exact, and it holds for every $A$.

- **(c)** Let $w_1,\dots,w_m$ be independent such samples and let $d$ be the nullity of $A$. The estimate $n-\operatorname{rank}(w_1,\dots,w_m)$ is never smaller than the rank of $A$, and it equals the rank with probability $\prod_{j=m-d+1}^{m}(1-q^{-j})>1-q^{d-m}/(q-1)$.

For a matrix over $\mathbb{F}_2$ the same holds with the computation carried out over $\mathbb{F}_4=\mathbb{F}_2(\omega)$: a solution $x_0+\omega x_1$ of a system over $\mathbb{F}_2$ consists of a solution $x_0$ and a null vector $x_1$, and a uniform null vector $w_0+\omega w_1$ over $\mathbb{F}_4$ consists of two independent uniform null vectors over $\mathbb{F}_2$.

### A27. Proposition 27 — A bound by the Durfee square; not located

*Lean: no.*

Let $\lambda$ be a partition with $k$ parts, and let $D$ be the side of its Durfee square.

- **(i)** The corank of $J_\lambda$ is at most $D$, for all values of the $h_m$ in any field.

- **(ii)** The mean of $(q^{\delta}-1)/(q-1)$, where $\delta$ is the corank of $J_\lambda$, is exactly $q^{-1}+q^{-2}+\dots+q^{-D}$.

- **(iii)** $\Pr[\det J_\lambda=0]\le q^{-1}+q^{-2}+\dots+q^{-D}<1/(q-1)$, with equality exactly when the corank never exceeds $1$. For a hook, where $D=1$, the probability is $1/q$.

### A28. Proposition 28 — Distinct hook lengths; elementary

*Lean: no.*

If the $D^2$ hook lengths $\alpha_i+\beta_j+1$ of the cells of the Durfee square of $\lambda$ are pairwise distinct, then $\Pr[\det J_\lambda=0]=1-\prod_{i=1}^{D}(1-q^{-i})$.

### A29. Proposition 29 — Windows of one Krylov sequence; elementary

*Lean: no.*

Let $Z$ be an $n\times n$ matrix over a field $\mathbb{F}$ and $s$ a seed.

- **(i)** For every subspace $W$ of dimension $k$ and every $m\ge0$,

$$ \Delta_W(m)=\sum_{I,J}[O_k(Z,s)]_{I} \bigl((\wedge^kZ)^m\bigr)_{I,J} [B_W^{T}]_{J}. $$

So $\Delta_W$ satisfies the linear recurrence $\sum_{j=0}^{N}a_j \Delta_W(m+j)=0$ for $m\ge0$, where $\sum_ja_jx^j=\prod_I(x-\xi_I)$ is the characteristic polynomial of $\wedge^kZ$. The $a_j$ are polynomials with integer coefficients in the entries of $Z$.

- **(ii)** Suppose that the $N$ products $\xi_I$ are distinct and nonzero and that the seed is cyclic. Then for every $a\ge0$ the $N\times N$ matrix whose rows are the vectors $\bigl([O_k(Z,sZ^m)]_{I}\bigr)_I$, $a\le m<a+N$, is nonsingular. In particular no subspace of dimension $k$ fails $N$ consecutive windows.

- **(iii)** Let the seed be cyclic. The common kernel $W$ of the rows $sZ^{k-1},\dots,sZ^{n-2}$ has dimension $k$, and the $n-1$ windows at the shifts $0,\dots,n-2$ all fail on it.

- **(iv)** The condition on the products cannot be dropped from (ii). For $Z=\operatorname{diag}(1,-1,2,-2)$ over $\mathbb{Q}$ and the cyclic seed $s=(1,1,1,1)$, every window fails on the plane spanned by $(1,1,0,0)^{T}$ and $(0,0,1,1)^{T}$.

### A30. Proposition 30 — Finite fields; elementary, from Theorem 23

*Lean: no.*

Let $Z$ be an invertible $n\times n$ matrix over $\mathbb{F}_q$.

- **(i)** If $Z^d=I$, then $\Delta_W(m+d)=\Delta_W(m)$ for all $m$: the set $\mathcal E(W)$ is a union of residue classes modulo $d$.

- **(ii)** Suppose that the characteristic polynomial $g$ of $Z$ is *primitive*: irreducible, with roots of multiplicative order $q^n-1$. Let $s\ne0$. Then $m\mapsto sZ^m$ is a bijection from the residues modulo $q^n-1$ to the nonzero seeds. So among any $q^n-1$ consecutive shifts the failing ones correspond to the nonzero seeds $s'$ for which $O_k(Z,s')$ is not injective on $W$; there are at most

$$ \frac{(q^k-1)(q^{n-k}-1)}{q-1} $$

of them; and no $N$ consecutive windows fail.

- **(iii)** (Integer data.) Let $Z$ be a matrix and $s$ a seed with integer entries, and $W$ a subspace of $\mathbb{Q}^n$ of dimension $k$. Let $p$ be a prime such that the characteristic polynomial of $Z$ is primitive modulo $p$ and $s\not\equiv0$ modulo $p$. Then any $p^n-1$ consecutive shifts contain at most $(p^k-1)(p^{n-k}-1)/(p-1)$ elements of $\mathcal E(W)$.

### A31. Proposition 31 — Characteristic zero; from known theorems

*Lean: no.*

Let $\mathbb{F}$ have characteristic zero.

- **(i)** For every $Z$, every seed and every $W$, the set $\mathcal E(W)$ is the union of a finite set and of finitely many arithmetic progressions.

- **(ii)** Let $Z$ be invertible with distinct eigenvalues. Then the number of single shifts and of progressions needed in (i) is at most $\exp\bigl((6N)^{3N}\bigr)$, for every seed and every $W$. If moreover no quotient $\xi_I/\xi_{I'}$ of two different products is a root of unity and the seed is cyclic, then $\mathcal E(W)$ is finite for every $W$, with at most $\exp\bigl((6N)^{3N}\bigr)$ elements.

- **(iii)** Let $\mathbb{F}$ be a subfield of the real numbers, let the eigenvalues of $Z$ be real and positive with distinct products $\xi_I$, and let the seed be cyclic. Then $\mathcal E(W)$ has at most $N-1$ elements for every $W$. For $k=1$ and for $k=n-1$ this is attained: for any $n-1$ shifts some $W$ fails at exactly these shifts.

### A32. Corollary 32 — Failing shifts for integer data; (a) and (b) conditional on Hypothesis S

*Lean: no.* **Parts (a) and (b) are conditional on Hypothesis S (list C).**

Let $Z$ be a matrix and $s$ a seed with integer entries, and let $W$ be a subspace of $\mathbb{Q}^n$ of dimension $k$ given by a matrix $B_W$ with integer entries. Let $M$ bound the absolute values of the coefficients of the characteristic polynomial of $\wedge^kZ$ and of $\Delta_W(0),\dots,\Delta_W(N-1)$.

- **(a)** Assume Hypothesis S. Then $\mathcal E(W)$ can be computed, as a finite set and finitely many residue classes from a point on. In particular it can be decided whether every window is injective on $W$.

- **(b)** Assume Hypothesis S. If $Z$ is invertible, no quotient of two different products $\xi_I$ is a root of unity and the seed is cyclic, then every failing shift is at most $\theta(N,M)$: every later window is injective on $W$.

- **(c)** Without any hypothesis: an algorithm that decides, for all such $Z$, $s$ and $W$, whether every window is injective on $W$ exists if and only if the Skolem problem for integer sequences is decidable. For $k=1$ the two problems are the same.

### A33. Proposition 33 — When the solver answers; elementary

*Lean: the algebra of (i) and (ii) only.*

Let $P$ be any $n\times n$ matrix over $\mathbb{F}_q$, invertible or not, let $B=AP$, and let $b$ be any vector. Run step 2 of Algorithm $\mathcal S$ with $B$ and $b$.

- **(i)** If $b$ lies in the column space of $B^n$, the loop ends with probability $1$, after at most $2-\ln\phi(q)$ rounds on average, and $x=Py$ satisfies $Ax=b$.

- **(ii)** Otherwise the multiplier is discarded with probability $1$, after at most $q/(q-1)$ rounds on average.

- **(iii)** So $\alpha_{\mathcal F}(A,b)$ is the probability that $b$ lies in the column space of $(AP)^n$, and

$$ \alpha_{\mathcal F}(A)=\mathbb{E}\bigl[q^{ \operatorname{rank}((AP)^n)-\operatorname{rank} A}\bigr],\qquad 1-\varepsilon_{\mathcal F}(A) \le \alpha_{\mathcal F}(A) \le 1-\varepsilon_{\mathcal F}(A)\Bigl(1-\frac1q\Bigr). $$

For every $b$ in the column space of $A$, $\alpha_{\mathcal F}(A,b)\ge1-\varepsilon_{\mathcal F}(A)$. For a $b$ outside it, no multiplier leads to an answer.

### A34. Proposition 34 — Exact values and sharpness; elementary

*Lean: (i), and the key step of (ii).*

Let $C$, $N$, $a$, $b$ and $F(C,N)$ be as above.

- **(i)** With $m=\min(a,b)$,

$$ \frac{(q^a-1)(q^b-1)}{q^m-1} \le F(C,N) \le \frac{(q^a-1)(q^b-1)}{q-1}. $$

If $m=1$ the two sides agree. So on every matrix of rank $1$ or $n-1$ exactly $q^{n-1}-1$ of the $q^n-1$ field multipliers fail: a proportion $(q^{n-1}-1)/(q^n-1)<1/q$, which is the value $\kappa(q,n,1)=\kappa(q,n,n-1)$ of Proposition 25.

- **(ii)** Let $n=2a$, let $L$ be the subfield of $K$ with $q^a$ elements and let $\theta\in K\setminus L$. Then $F(L,L)=q^a-1$, the lower bound. The set $N_\theta=\{x+\theta x^q:x\in L\}$ is a subspace of dimension $a$ with $F(L,N_\theta)=(q^a-1)^2/(q-1)$, the upper bound, and every nonzero intersection $hL\cap N_\theta$ is a line. The proportion of failing multipliers for this pair is $(q^a-1)/\bigl((q-1)(q^a+1)\bigr)$, which tends to $1/(q-1)$ as $a$ grows. So the constant $1/(q-1)$ of Corollary 24 cannot be replaced by a smaller one, and over $\mathbb{F}_2$ the proportion of field multipliers that fail on a matrix can be as close to $1$ as one likes.

- **(iii)** A uniform invertible matrix fails on $A$ with probability exactly $\kappa(q,n,r)$, for every matrix $A$ of rank $r$. With Proposition 25: $\kappa(q,n,r)$ is the least value that the failure probability on the worst matrix of rank $r$ can have for any distribution on invertible multipliers, on one side or on both, and the uniform distribution has it.

- **(iv)** For every nonzero $h$, the pairs $(C,N)$ of subspaces of dimensions $r$ and $n-r$ with $hC\cap N\ne0$ are a proportion $\kappa(q,n,r)$ of all such pairs. So the mean of $F(C,N)/(q^n-1)$ over the pairs is $\kappa(q,n,r)$: on average over the matrices of rank $r$ the field family fails exactly as often as a uniform invertible matrix.

### A35. Proposition 35 — Multipliers with a common invariant subspace; elementary

*Lean: (i).*

Let $\mathcal P$ be a set of invertible $n\times n$ matrices over $\mathbb{F}_q$, and suppose that a subspace $W$ with $0<w=\dim W<n$ is carried to itself by every member of $\mathcal P$.

- **(i)** For every $r$ with $1\le r\le n-w$ or $w\le r\le n-1$ there is a matrix $A$ of rank $r$ on which every member of $\mathcal P$ fails. For every distribution on $\mathcal P$ its failure probability on $A$ is $1$ and its answer probability is at most $1/q$. This applies to the matrices $M_h$ for the units $h$ of $\mathbb{F}_q[t]/(g)$ whenever $g$ is reducible, and then such a matrix exists for every rank from $1$ to $n-1$; the unit triangular Toeplitz matrices ($g=t^n$) and the invertible circulant matrices ($g=t^n-1$) are instances. It applies to the invertible diagonal matrices with entries in any field that contains $\mathbb{F}_q$, and to the invertible triangular matrices.

- **(ii)** If every member of $\mathcal P$ is lower triangular and $A$ is strictly lower triangular, then $AP$ is nilpotent for every $P\in\mathcal P$, and so is $QAP$ for $P,Q\in\mathcal P$. The solver then answers no right-hand side except $0$, and the answer probability is $q^{-r}$.

### A36. Proposition 36 — Deciding a system; elementary

*Lean: (i).*

Suppose that black boxes for $A$ and for $A^{T}$ are given, and let $b$ be any vector.

- **(i)** If $b$ is not in the column space of $A$, a uniform vector $w$ of the null space of $A^{T}$ has $w\cdot b=0$ with probability exactly $1/q$. A vector $w$ with $A^{T}w=0$ and $w\cdot b\ne0$ proves that $Ax=b$ has no solution, and one product by $A^{T}$ and one inner product verify it.

- **(ii)** Let $q\ge3$. Try one multiplier on $A$ and $b$; if it is discarded, draw $w=v-\mathcal S(A^{T}v)$ for a uniform $v$ and test $w\cdot b$; repeat. This ends for every $b$: with a solution if there is one, after fewer than $(q-1)/(q-2)$ attempts on average, and with a certificate otherwise, after $q/(q-1)$ attempts on average. It never returns a solution of an inconsistent system or a certificate against a consistent one.

### A37. Lemma of Section 11 (unnumbered in the proof)

*Lean: no. In the proof it concerns the vector u with generating function ∏(1 − γ^(j−1) t)^(−1), j = 1..n, for γ of multiplicative order at least n.*

For $1\le k\le n$ and every set $I=\{l_0<\dots<l_{k-1}\}\subseteq\{0,\dots,n-1\}$, the minor $\det\bigl(u_{l_b-a}\bigr)_{0\le a,b<k}$ of the triangular Toeplitz matrix $T_k(u)$ is nonzero.

## B. Cited from the literature

Published statements as the proof uses them. "Read" says how the source was read; "formal" means the statement
is used from a Lean library and is checked by the kernel with the rest of the project.

| No. | Statement | Source | Read |
|---|---|---|---|
| B1 | **Schwartz–Zippel lemma.** A nonzero polynomial of total degree $d$ in several variables vanishes at a point drawn uniformly from $S^m$, $S$ a finite subset of the field, with probability at most $d/\lvert S\rvert$. | Schwartz; Zippel | formal (Mathlib) |
| B2 | **Jacobi's bialternant formula.** $V\cdot s_\lambda = \pm a_{\lambda+\delta}$: the Vandermonde determinant times the Schur polynomial is the alternant. | Macdonald, *Symmetric Functions*, I (3.1) | formal (TauCeti) |
| B3 | **Cauchy–Binet formula** for the determinant of a product of rectangular matrices. | classical | formal (TauCeti) |
| B4 | The characteristic polynomial of the companion matrix $C_g$ is $g$. | classical | formal (TauCeti) |
| B5 | The number of subspaces identity used for exact injectivity (Möbius inversion on the lattice of subspaces; the critical theorem of Crapo and Rota). | the source cited at Proposition 10 of the proof (its Theorem 2.17) | formal (TauCeti), source in part |
| B6 | **Kaltofen–Saunders, Theorem 2.** For a matrix $A$ of rank $r$, a random unit upper triangular Toeplitz matrix $U$ and a random unit lower triangular Toeplitz matrix $L$ with entries from a finite set $S$: all leading minors of orders $1,\dots,r$ of $UAL$ are nonzero with probability at least $1 - r(r+1)/\lvert S\rvert$. | Kaltofen and Saunders (1991) | in full |
| B7 | **Kaltofen–Saunders, Lemma 3 and Theorem 4.** If the leading $r\times r$ block of a matrix of rank $r$ is nonsingular, a uniform random solution of a consistent singular system is obtained from that block. | Kaltofen and Saunders (1991) | in full |
| B8 | **Pan–Zhao, Theorem 7.1 and Corollary 7.1.** For a nonsingular $A$ and an $f$-circulant matrix $T$ whose first column consists of indeterminates, no leading minor of $AT$ vanishes identically. | Pan and Zhao | in part |
| B9 | **Wiedemann's formula.** If the minimal polynomial $X^s+f_{s-1}X^{s-1}+\dots+f_0$ of $b$ under $A$ has $f_0\ne0$, then $x = -(A^{s-1}+f_{s-1}A^{s-2}+\dots+f_1)b/f_0$ solves $Ax=b$. | Wiedemann (1986), as in Mulders (2000), Section 1 | at second hand |
| B10 | **Mulders, Lemma 2.2.** For a square matrix $A$ the following are equivalent: $X^2$ does not divide its minimal polynomial; its column space and its null space meet in $0$; they span the space. Such a matrix is called *good*. | Mulders (2000), report | in full |
| B11 | **Mulders, Lemma 2.1.** If $A$ is good, then $b$ lies in the column space of $A$ exactly when $X$ does not divide the minimal polynomial of $b$ under $A$. | Mulders (2000); credited there to Villard | in full |
| B12 | **Mulders, Lemmas 2.3 to 2.5.** $P$ is a *good preconditioner* for $A$ if the column space of $PA$ and the null space of $A$ span the space; equivalently the row space of $AP$ and the left null space of $A$ span. Then $PA$ and $AP$ are good, they have the rank of $A$, and for $b$ in the column space of $A$ the Wiedemann solution $x(PA,Pb) = P\,x(AP,b)$ solves $Ax=b$. | Mulders (2000) | in full |
| B13 | **Mulders, Corollary 3.1.** His random sparse matrix $P=Q\hat Q$ with entries from a finite set $U\ni0$ is a good preconditioner for a matrix of rank $r$ with probability at least $p^2$, $p=(1-r/k^{\lambda})(1-d-d^2)$, $d=1/\lvert U\rvert$, over a field of any size; for $U=\{0,1\}$ and $\lambda\ge3$ this is at least $1/32$. | Mulders (2000); the constant $1/32$ from the proof of his Lemma 7.2 | in full |
| B14 | **Mulders, Lemma 3.9.** The expected number of nonzero entries of $Q$ and $\hat Q$ is at most $\lambda(n+m)\log k\,(1+\log k)$; a product by the preconditioned matrix costs that many operations and one product by $A$. | Mulders (2000) | in full |
| B15 | **Mulders, Lemma 4.5.** If $uA=0$ and $ub\ne0$ then $Ax=b$ has no solution. His Corollary 4.2: such a $u$ is produced by his construction with probability at least $(1-1/\lvert U\rvert)p^2$. | Mulders (2000); the lemma is called well known there | in full |
| B16 | **Skolem–Mahler–Lech theorem.** The set of zeros of a linear recurrence sequence over a field of characteristic zero is the union of a finite set and finitely many arithmetic progressions. | Skolem; Mahler; Lech; in the form given by Bacik | in part |
| B17 | **Evertse–Schlickewei–Schmidt, Theorem 1.2.** A nondegenerate linear recurrence sequence of order $N$ over a field of characteristic zero has at most $\exp((6N)^{3N})$ zeros. | Evertse, Schlickewei and Schmidt | in part |
| B18 | The Skolem problem is decidable for sequences of algebraic numbers of order at most $3$ and for real algebraic sequences of order $4$; it is open for integer sequences of order $5$. | Mignotte, Shorey and Tijdeman; Vereshchagin; as reported by Bacik | at second hand |
| B19 | The arithmetic progressions in the zero set of a linear recurrence sequence can be computed. | Berstel and Mignotte, as quoted by Chonev, Ouaknine and Worrell | at second hand |
| B20 | **Blokhuis–Lavrauw.** A subspace of $\mathbb{F}_q^{rt}$ that is scattered with respect to the Desarguesian spread coming from $\mathbb{F}_{q^t}^{r}$ has dimension at most $rt/2$. A scattered linear set of rank $k$ has $(q^k-1)/(q-1)$ points. | Blokhuis and Lavrauw (2000), read in Lavrauw's survey, Theorem 3.6 and Section 4.3 | at second hand; survey in part |
| B21 | The number of ordered pairs of coprime monic polynomials of degree $n\ge1$ over $\mathbb{F}_q$ is $q^{2n}-q^{2n-1}$. | as in ref. cited at Proposition 9 of the proof (Theorem 4.1 there) | in part |
| B22 | **Irreducible binomials.** For $f\in\mathbb{F}_q^{*}$ of multiplicative order $e$: $t^n-f$ is irreducible over $\mathbb{F}_q$ exactly when every prime factor of $n$ divides $e$ and does not divide $(q-1)/e$, and $q\equiv1 \pmod 4$ if $4$ divides $n$. | Lidl and Niederreiter, *Finite Fields*, Theorem 3.75 | at second hand |
| B23 | **Principal specialization.** $s_\lambda(1,\gamma,\dots,\gamma^{n-1}) = \gamma^{b(\lambda)}\prod_{x\in\lambda}(1-\gamma^{\,n+c(x)})/(1-\gamma^{\,h(x)})$, with $b(\lambda)=\sum_i(i-1)\lambda_i$, $c$ the content and $h$ the hook length. | Stanley, *Enumerative Combinatorics* 2, Theorem 7.21.2 | in part |
| B24 | **Forbes–Shpilka, Theorem 4.1.** The $k\times n$ matrices with entries $(\gamma^i\alpha)^j$, $\gamma$ of multiplicative order at least $n$, fail to be injective on a given subspace of dimension $k$ for at most $nk-\binom{k+1}{2}$ values of $\alpha$. A later analysis gives at most $k(n-k)$ nonzero values (Guo, Lemma 2.4). | Forbes and Shpilka; Guo | in part |
| B25 | **Gabizon–Raz.** The $k\times n$ matrices with entries $\alpha^{ij}$ fail on a given subspace of dimension $k$ for at most $nk^2$ values of $\alpha$. | Gabizon and Raz (2008), Lemma 6.1, as quoted by Forbes and Shpilka | at second hand |
| B26 | **Eberly, Lemma 4.2.** For a uniform seed $s$ the first $d_x$ terms of the sequence $sZ^ix$ are independent and uniform. | Eberly | in part |
| B27 | **Chen and others, Theorem 6.3.** With butterfly-network preconditioners with entries from $S$, the leading minor of order $r$ vanishes with probability at most $2r\lceil\log_2n\rceil/\lvert S\rvert$. | Chen, Eberly, Kaltofen, Saunders, Turner and Villard | in part |
| B28 | **Anzis and others.** A Jacobi–Trudi determinant over $\mathbb{F}_q$ vanishes with probability at least $1/q$, with equality exactly for hooks, rectangles and staircases; the probability is $1/q+O(1/q^2)$ for each shape; the value $1-\prod_{i=1}^{k}(1-q^{-i})$ is attained by shapes with $k$ parts and large gaps between the parts. | Anzis and others, Theorems 5.5 and 7.8, Proposition 5.9 | in part |
| B29 | **Wozencraft count.** In a field, a nonzero element and its product by an element $h$ determine $h$; so for subspaces the number of $h$ carrying a nonzero vector of one into the other is bounded by a count of pairs. | Massey; Justesen; read in Shpilka's survey, Lemma 4.1 and Corollary 4.4 | at second hand |
| B30 | **Fitting's lemma.** For an endomorphism $B$ of a space of dimension $n$, the space is the direct sum of the range of $B^n$, on which $B$ is invertible, and the kernel of $B^n$, on which $B$ is nilpotent. | classical | not looked up; proved in Lean in the form used (A33) |
| B31 | **Matrix-tree theorem.** The Laplacian matrix of a connected graph on $n$ vertices has rank $n-1$ over a field whose characteristic does not divide the number of spanning trees. | classical | not looked up |
| B32 | **Euler's pentagonal number theorem.** $\prod_{j\ge1}(1-x^j)=\sum_{k\in\mathbb{Z}}(-1)^kx^{k(3k-1)/2}$. | classical | not looked up; checked numerically in the benchmark |

Not in list B, because they are not established: the conjectured bound of Anzis and others for Jacobi–Trudi
determinants (their Conjecture 5.10), and every statement about costs of published algorithms that the proof
quotes in its Table 4 from sources read in part.

## C. Assumed, not proved

### C0. Hypothesis S, as stated in the proof (Section 15)

*Assumed. Not proved in the proof and not taken from the literature; it is a weaker form of item C32 below. Only Corollary 32 (a), (b) depends on it.*

**Hypothesis S** (an effective solution of the Skolem problem). There are computable functions $\theta(N,M)$ and $\psi(N)\ge1$ of positive integers with the following property. Let $(u_m)_{m\ge0}$ be a sequence of integers with $u_{m+N}=c_1u_{m+N-1}+\dots+c_Nu_m$ for all $m\ge0$, where the $c_i$ are integers, and let $M$ bound the absolute values of $c_1,\dots,c_N$ and of $u_0,\dots,u_{N-1}$. Then (1) if the sequence has a zero, it has one with $m\le\theta(N,M)$; and (2) for $m,m'>\theta(N,M)$ with $m\equiv m'$ modulo $\psi(N)$, $u_m=0$ exactly when $u_{m'}=0$.

### C1 to C41. The statements of the supplied archive

Forty-one Lean 4 files were supplied. Each defines a proposition `Statement` and ends with `theorem statement : Statement := sorry`: the statement is given and its proof is omitted. They are listed here as assumed true, as instructed. The files contain no comments, and each `Statement` is a conjunction of propositions defined earlier in its file, so **the Lean file is the statement**; the title below is the file name and the components are copied from the file. A plain-language reading is given only for the two that were read in full (C20 and C32). The others should be read from their files before they are used.

| No. | File (lines) | Components of `Statement`, as written in the file |
|---|---|---|
| C1 | `AbcInequalityFields.lean` (89) | `AbcStatement.SharpInequalityAllDegrees ∧ Arithmetic.FixedDegree.SharpInequalityFixedDegree ∧ Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree` |
| C2 | `AbcInequalityRationals.lean` (51) | `AbcStatement.AbcInequality` |
| C3 | `AbcInequalityRelative.lean` (72) | `RelativeForm ∧ AllDegrees` |
| C4 | `ArtinHolomorphy.lean` (62) | `ArtinLSeries.ArtinConjecture` |
| C5 | `BogomolovMiyaokaYau.lean` (331) | `Arithmetic.Parshin.SchemeSetting.ComputableBounds ∧ Arithmetic.Parshin.SchemeSetting.SectionIdentities ∧ Arithmetic.Parshin.SchemeSetting.DegreeIdentities ∧ Arithmetic.Parshin.SchemeSetting.NodeIdentities ∧ Arithmetic.Parshin.SchemeSetting.RankEq ∧ Arithmetic.Parshin.SchemeSetting.FibreIdentities ∧ Arithmetic.Parshin.SchemeSetting.GlobalModel` |
| C6 | `BombieriLangConjecture.lean` (228) | `BombieriLangBound ∧ LangVojtaFiniteness` |
| C7 | `BombieriLangHeights.lean` (428) | `WithForms ∧ FromEquations ∧ ExplicitlyComputed` |
| C8 | `BombieriLangHypersurface.lean` (194) | `WithForms ∧ FromEquations ∧ Arithmetic.VojtaInequality.SchemeSetting.SizedDataExist` |
| C9 | `ClassGroupsAndFields.lean` (142) | `ExplicitBounds.CountingFieldsBounds.TowerConstants.CountsFiveExponentials ∧ ExplicitBounds.CountingFieldsBounds.TowerConstants.countsSixExponentials` |
| C10 | `DedekindConjecture.lean` (26) | `Quotient ∧ Compositum` |
| C11 | `EffectiveFaltings.lean` (124) | `(∃ a : ℕ → ℕ, StatementWith a) ∧ AbelianSetting.AdditionLawsExist` |
| C12 | `EffectiveFaltingsCosets.lean` (433) | `ExplicitWith Arithmetic.VojtaEffective.vojtaConst ∧ AckermannBounds ∧ CutOutInWeight` |
| C13 | `EffectiveMordell.lean` (123) | `Arithmetic.CurveHeights.Plane ∧ Arithmetic.SmoothCurve.PlaneGenus` |
| C14 | `EffectiveMordellSharp.lean` (126) | `Special ∧ AllDegrees` |
| C15 | `EffectiveRidout.lean` (55) | `Arithmetic.Roth.ridoutWith_explicit` |
| C16 | `EffectiveRoth.lean` (29) | `ExplicitBounds.RothTheorem.rpow_lt_abs_sub_of_rothExplicitThreshold` |
| C17 | `EffectiveShafarevich.lean` (104) | `Arithmetic.SmoothCurve.SmallModel (fun b => ack 28 (b + 5))` |
| C18 | `EffectiveSubspace.lean` (77) | `ExplicitBounds.SubspaceTheorem.exists_hyperplane_of_singleBound` |
| C19 | `ErdosSzemeredi.lean` (65) | `Corollaries.SumProduct.ExplicitConstantsForm.ThreeSets ∧ Corollaries.SumProduct.ExplicitConstantsForm.ManyTerms` |
| C20 | `ExtendedRiemannHypothesis.lean` (16) | `∀ (F : Type) [Field F] [NumberField F], ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧ (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧ (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)` |
| C21 | `FourTermEquation.lean` (39) | `Bound` |
| C22 | `FueterPolyaConjecture.lean` (284) | `IntegerStatement ∧ RationalCase` |
| C23 | `FueterPolyaExplicit.lean` (21) | `Arithmetic.Deduction.RationalValues.InjectiveFrom 421` |
| C24 | `HeightConjecture.lean` (312) | `Arithmetic.AbelianHeights.Semiabelian.StableHeightWith (fun g n d => ack 28 (g + n + d + 5)) ∧ Arithmetic.AbelianHeights.Dual.StableNeronHeightWith (fun g n d => ack 28 (g + n + d + 5)) ∧ Arithmetic.AbelianHeights.Semiabelian.DegreeIsStable ∧ Arithmetic.AbelianHeights.Semiabelian.SlopeSharp ∧ Arithmetic.AbelianHeights.Dual.AllVarietiesOccurInFamilies` |
| C25 | `LangSilvermanConjecture.lean` (381) | `CanonicalHeights.PolynomialBounds.LangSilverman ∧ CanonicalHeights.PolynomialBounds.OverGround ∧ CanonicalHeights.PolynomialBounds.HeightGap` |
| C26 | `MordellPlaneCurves.lean` (72) | `ExplicitBounds.CurveHeights.mordell_height_max_le` |
| C27 | `PolynomialValues.lean` (58) | `FewValues ∧ Sectors` |
| C28 | `SerreUniformityQuestion.lean` (113) | `LargeImageAbove (2 ^ 2 ^ 2 ^ 20) ∧ StrongUniformity ∧ SerreUniformity ∧ SerreUniformityRatAbove (2 ^ 2 ^ 161)` |
| C29 | `ShafarevichVarieties.lean` (245) | `Hypersurfaces ∧ Varieties` |
| C30 | `SharpMordellConjecture.lean` (787) | `ExplicitInequalities ∧ SharpInequality ∧ Comparisons ∧ ExplicitConstantsForm ∧ AckermannBounds ∧ AuxiliaryInequalities ∧ Families ∧ Rings` |
| C31 | `SkolemPositivity.lean` (215) | `Arithmetic.Roth.Positivity.ClassFormExists ∧ Arithmetic.Roth.Positivity.ClassFormCount ∧ Arithmetic.Roth.Positivity.SignThresholdEffective ∧ Arithmetic.Roth.Positivity.PositivityStableOrOscillating ∧ Arithmetic.Roth.Positivity.PositivityTame ∧ Arithmetic.Roth.Positivity.PositivitySimpleDominant ∧ Arithmetic.Roth.Positivity.PositivityOrderFive ∧ Arithmetic.Roth.Positivity.simpleListDominant ∧ Arithmetic.Roth.Positivity.positivitySimple ∧ Arithmetic.Roth.Positivity.ultimatePositivitySimple` |
| C32 | `SkolemProblem.lean` (183) | `Arithmetic.Roth.Subspace.SkolemDecidable ∧ Arithmetic.Roth.Subspace.SkolemZeroSet ∧ Arithmetic.Roth.Subspace.skolemBound_explicit ∧ Arithmetic.Roth.Subspace.computable_skolemExplicit ∧ Arithmetic.Roth.Subspace.positivityDecision ∧ Arithmetic.Roth.Subspace.skolemZerosPeriodic_explicit ∧ Arithmetic.Roth.Subspace.positivity_explicit` |
| C33 | `SzpiroConjecture.lean` (195) | `OverField ∧ ConstantComputable ∧ OverRationals` |
| C34 | `SzpiroConjectureSharp.lean` (255) | `OverField ∧ OverRationals` |
| C35 | `TorsionConjecture.lean` (90) | `Torsion ∧ TorsionPoints.CMFieldProperties` |
| C36 | `UniformBombieriLang.lean` (104) | `UniformPoints.PointBounds.Uniform ∧ UniformPoints.PointBounds.Lang ∧ UniformPoints.PointBounds.Count` |
| C37 | `UniformMordellCount.lean` (75) | `Arithmetic.SmoothCurve.UniformPoints Arithmetic.CurveBounds.degreeBound` |
| C38 | `UniformMordellCountSharp.lean` (118) | `Count ∧ Model` |
| C39 | `VojtaConjecture.lean` (390) | `Arithmetic.TowerBounds.vojtaExplicit ∧ Arithmetic.TowerBounds.vojtaBothDegrees` |
| C40 | `ZilberPinkConjecture.lean` (315) | `PureShimura.ZilberPink ∧ MixedShimura.ZilberPink ∧ PureShimuraBounds.EffectiveBound ∧ MixedShimuraBounds.EffectiveBound` |
| C41 | `ZilberPinkHeights.lean` (397) | `PureShimuraBounds.ModelHeights ∧ PureShimuraBounds.AnyModelBounds ∧ MixedShimuraBounds.Models.Heights` |

### Readings of the two archive statements that were read in full

**C20, `ExtendedRiemannHypothesis.lean`.** For every number field $F$ there is an entire function $Z$ with
$Z(s) = (s-1)\,\zeta_F(s)$ for $\operatorname{Re} s>1$, and every zero of $Z$ with $\operatorname{Re} s>0$ has
$\operatorname{Re} s = 1/2$. That is the Riemann hypothesis for the Dedekind zeta function of every number field.

**C32, `SkolemProblem.lean`.** For integer linear recurrence sequences given by coefficients and initial values:

- it is decidable whether the sequence has a zero (`SkolemDecidable`);
- the zero set is computable as a finite list together with finitely many arithmetic progressions
  (`SkolemZeroSet`);
- if a sequence of order $N$ with coefficients and initial values bounded by $M$ has a zero, it has one at an index at
  most an explicit computable function of $N$ and $M$, defined in the file (`skolemBound_explicit`,
  `computable_skolemExplicit`); the function contains an iterated exponential of height four;
- beyond that index the zeros are periodic with an explicit period depending only on $N$
  (`skolemZerosPeriodic_explicit`);
- for sequences whose characteristic polynomial is separable with nonzero constant term, positivity of all terms is
  decidable, and it is settled by the terms up to an explicit index (`positivityDecision`, `positivity_explicit`).

Hypothesis S (C0) is the third and fourth of these with the functions left unspecified.

### What this list does not contain

- Remarks, observations and measurements of the proof (for instance the observed limit $1-q/(q^2-1)$ of the answer
  probability, and every measured table). They are not established.
- Conjectures of the literature.
- The statements of costs in the proof's Table 4.

### Three cautions for the use of list C

1. To the compiler's knowledge, the titles in list C name statements that are open problems in the published
   literature, or explicit and effective forms that go beyond what is published: among them the abc inequality,
   the Riemann hypothesis for Dedekind zeta functions, the conjectures of Vojta, Bombieri–Lang, Szpiro and
   Zilber–Pink, effective forms of the theorems of Roth, Faltings and Schmidt, and the Skolem problem. They are in
   this file because they were supplied and are to be assumed, not because a proof has been seen. No proof of any
   of them was available to the compiler, and none was checked.
2. Statements of this strength imply a great deal. A consequence drawn from list C is no stronger than list C, and
   should carry the words "assuming" and the item number. In the proof, only Corollary 32 (a), (b) is of this kind.
3. Thirty-nine of the forty-one items were not read beyond the names of their components. Before one is used,
   its Lean file should be read: the file name is only a title, and the formal statement may be narrower, wider
   or differently quantified than the conjecture the title suggests.

---

## Note of 15 December 2026

*Added to the repository copy. Not part of the file of 8 December 2026.*

**The source of list C.** "The archive of formal statements supplied to the author" is `statements_only.tar.gz`, published by Levent Alpöge on 7 December 2026 at <https://alpo.ge/statements_only.tar.gz> (69,913 bytes; SHA-256 beginning 8320c39d8c43ba74). His announcement says that the results were obtained with a colleague, whom he does not name, and with heavy use of Claude, and that the proofs would be released later.

**Formal proofs since.** On 12 December 2026 the proofs were sent to Andrew Sutherland as 15 Lean projects with 100,327 modules and 14,577,554 lines. His verification page, <https://math.mit.edu/~drew/alpoge-anon-claude/index.html>, last updated on 14 December 2026, reports that all 41 published statements are proved, that every proof depends only on Lean's three standard axioms, and that Lean's kernel accepts it. The page says that whether the statements say what is intended is a separate question. The identifiers in the posted proofs are machine-made strings, and no written account of the proofs was found on 15 December 2026. The proofs were not built or checked for this repository.

**Standing.** The rule of this file is unchanged: a result that uses anything from list C is conditional and is marked so. What has changed is the standing of the condition. On 8 December the items of list C were assumptions without proofs. Since 14 December each has a Lean proof that passed an independent check by Lean's kernel. No account of these proofs that people can follow was found on 15 December 2026.

**C0 and C32.** `SkolemProblem.lean` was read again in full on 15 December 2026, in the copy that the verification page checked. Its parts `skolemBound_explicit`, `computable_skolemExplicit` and `skolemZerosPeriodic_explicit` are clauses (1) and (2) of Hypothesis S with explicit functions θ and ψ. The report's addition of 15 December 2026 and its document [Recent work and avenues](../docs/recent-work.md) write them out. In this repository only Hypothesis S is used, in R35 of the report.

**Other formal work of the same source.** Neither item is used in this repository.

- D1. The Riemann hypothesis, in the form of Mathlib's `RiemannHypothesis`, and its form for Dirichlet L-functions. The Lean archive was released on 20 November 2026, and the Lean FRO and the Mathlib Initiative confirmed the proof of the first on 21 November 2026 (<https://leanprover-community.github.io/blog/posts/riemann-hypothesis/>).
- D2. A finite-time singularity for the three-dimensional Euler equations, with T. Buckmaster and M. P. Coiculescu: [arXiv:2611.26772](https://arxiv.org/abs/2611.26772), described in its arXiv record as Lean formalized. Not read.
