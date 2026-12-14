/-
The counting lemma without a hypothesis on the factors of the matrix polynomial (Theorem 7).

For any matrix `Z` and any `B` of rank `k`, the seeds `s` with `det (O_k(Z, s) B) = 0` are
counted against the pairs (`p`, `s`) with `p` a nonzero polynomial of degree below `k` and
`s p(Z)` in the left kernel of `B`.  For each `p` the number of such seeds is at most
`q^(n - rank p(Z)) * q^(n - k)`.  When `Z` has a cyclic row vector, `n - rank p(Z)` is at most the
degree of `gcd(p, chi)`, which gives the bound of the written proof before its terms are grouped
by the divisor `gcd(p, chi)`.
-/
import OrbitSketch.Sketch
import OrbitSketch.TwoSided
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

open Matrix Module Polynomial

namespace OrbitSketch

/-! ### The double count without bijectivity -/

/-- Each bad element has at least `q - 1` witnesses, so `q - 1` times the number of bad elements
is at most the number of pairs (witness, element). -/
theorem card_bad_le_card_pairs {F V ι : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [Finite V] [Finite ι]
    (A : (ι → F) → V → V)
    (hA : ∀ (u : F) (c : ι → F) (h : V), A (u • c) h = u • A c h)
    (N : Submodule F V) :
    (Nat.card F - 1) * Nat.card {h : V // ∃ c : ι → F, c ≠ 0 ∧ A c h ∈ N}
      ≤ Nat.card (Σ c : {c : ι → F // c ≠ 0}, {h : V // A c.1 h ∈ N}) := by
  classical
  have hw : ∀ b : {h : V // ∃ c : ι → F, c ≠ 0 ∧ A c h ∈ N},
      ∃ c : ι → F, c ≠ 0 ∧ A c b.1 ∈ N := fun b => b.2
  choose w hw0 hwN using hw
  have hsm : ∀ (u : Fˣ) (c : ι → F), c ≠ 0 → (u : F) • c ≠ 0 := by
    intro u c hc h0
    apply hc
    funext i
    have h4 := congrFun h0 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h4
    exact (mul_eq_zero.mp h4).resolve_left u.ne_zero
  have hfin : Finite (Σ c : {c : ι → F // c ≠ 0}, {h : V // A c.1 h ∈ N}) := by
    refine Finite.of_injective
      (fun x : (Σ c : {c : ι → F // c ≠ 0}, {h : V // A c.1 h ∈ N}) => (x.1.1, x.2.1)) ?_
    rintro ⟨⟨c, hc⟩, ⟨h, hh⟩⟩ ⟨⟨c', hc'⟩, ⟨h', hh'⟩⟩ heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    rfl
  let g : Fˣ × {h : V // ∃ c : ι → F, c ≠ 0 ∧ A c h ∈ N} →
      (Σ c : {c : ι → F // c ≠ 0}, {h : V // A c.1 h ∈ N}) := fun p =>
    ⟨⟨(p.1 : F) • w p.2, hsm p.1 _ (hw0 p.2)⟩,
      ⟨p.2.1, by rw [hA]; exact N.smul_mem _ (hwN p.2)⟩⟩
  have hg : Function.Injective g := by
    rintro ⟨u, b⟩ ⟨u', b'⟩ h
    have hb : b = b' := Subtype.ext (congrArg (fun x => (x.2.1 : V)) h)
    subst hb
    have h1 : (u : F) • w b = (u' : F) • w b := congrArg (fun x => (x.1.1 : ι → F)) h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hw0 b)
    have h2 := congrFun h1 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2 hi
    exact Prod.ext (Units.ext (mul_right_cancel₀ hi h2)) rfl
  have hcard := Nat.card_le_card_of_injective g hg
  rw [Nat.card_prod, Nat.card_units] at hcard
  exact hcard

/-- The seeds that a matrix `M` sends into a subspace `N` number at most the size of the left
kernel of `M` times the size of `N`. -/
theorem card_vecMul_mem_le {F : Type*} [Field F] [Finite F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) (N : Submodule F (Fin n → F)) :
    Nat.card {s : Fin n → F // s ᵥ* M ∈ N}
      ≤ Nat.card (LinearMap.ker Mᵀ.mulVecLin) * Nat.card N := by
  classical
  -- a chosen preimage of every vector in the image
  let σ : (Fin n → F) → (Fin n → F) := fun y =>
    if h : ∃ t : Fin n → F, t ᵥ* M = y then Classical.choose h else 0
  have hσ : ∀ t : Fin n → F, σ (t ᵥ* M) ᵥ* M = t ᵥ* M := by
    intro t
    have h : ∃ t' : Fin n → F, t' ᵥ* M = t ᵥ* M := ⟨t, rfl⟩
    simp only [σ, h, ↓reduceDIte]
    exact Classical.choose_spec h
  let g : {s : Fin n → F // s ᵥ* M ∈ N} → (LinearMap.ker Mᵀ.mulVecLin) × N := fun s =>
    (⟨s.1 - σ (s.1 ᵥ* M), by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose, Matrix.sub_vecMul,
          hσ, sub_self]⟩,
      ⟨s.1 ᵥ* M, s.2⟩)
  have hg : Function.Injective g := by
    intro s t h
    have h1 : s.1 ᵥ* M = t.1 ᵥ* M := congrArg (fun x => (x.2 : Fin n → F)) h
    have h2 : s.1 - σ (s.1 ᵥ* M) = t.1 - σ (t.1 ᵥ* M) :=
      congrArg (fun x => (x.1 : Fin n → F)) h
    rw [h1] at h2
    exact Subtype.ext (sub_left_injective h2)
  have hcard := Nat.card_le_card_of_injective g hg
  rwa [Nat.card_prod] at hcard

/-! ### The counting lemma for an arbitrary matrix -/

/-- The weight of a matrix at order `k`: the sum of `q^(n - rank p(Z))` over the nonzero
polynomials `p = ∑ c_j t^j` of degree below `k`.  It equals `q^k - 1` when every such `p(Z)` is
invertible. -/
noncomputable def rankWeight {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (Z : Matrix (Fin n) (Fin n) F) (k : ℕ) : ℕ :=
  ∑ c : Fin k → F, if c = 0 then 0
    else Nat.card F ^ (n - (∑ j : Fin k, c j • Z ^ (j : ℕ)).rank)

/-- The seeds that some nonzero polynomial of degree below `k` in `Z` sends into a subspace `N`:
`q - 1` times their number is at most the weight of `Z` times the size of `N`. -/
theorem card_bad_seedOp_le {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n k : ℕ}
    (Z : Matrix (Fin n) (Fin n) F) (N : Submodule F (Fin n → F)) :
    (Nat.card F - 1) * Nat.card {h : Fin n → F // ∃ c : Fin k → F, c ≠ 0 ∧ seedOp Z c h ∈ N}
      ≤ rankWeight Z k * Nat.card N := by
  have hA : ∀ (u : F) (c : Fin k → F) (h : Fin n → F), seedOp Z (u • c) h = u • seedOp Z c h :=
    fun u c h => seedOp_smul Z u c h
  refine le_trans (card_bad_le_card_pairs (seedOp Z) hA N) ?_
  rw [Nat.card_sigma]
  have hfib : ∀ c : {c : Fin k → F // c ≠ 0},
      Nat.card {h : Fin n → F // seedOp Z c.1 h ∈ N}
        ≤ Nat.card F ^ (n - (∑ j : Fin k, c.1 j • Z ^ (j : ℕ)).rank) * Nat.card N := by
    intro c
    have h3 := card_vecMul_mem_le (∑ j : Fin k, c.1 j • Z ^ (j : ℕ)) N
    rw [card_ker_mulVecLin, Matrix.rank_transpose] at h3
    exact h3
  calc ∑ c : {c : Fin k → F // c ≠ 0}, Nat.card {h : Fin n → F // seedOp Z c.1 h ∈ N}
      ≤ ∑ c : {c : Fin k → F // c ≠ 0},
          Nat.card F ^ (n - (∑ j : Fin k, c.1 j • Z ^ (j : ℕ)).rank) * Nat.card N :=
        Finset.sum_le_sum fun c _ => hfib c
    _ = rankWeight Z k * Nat.card N := by
        rw [← Finset.sum_mul, rankWeight]
        congr 1
        rw [← Finset.sum_subtype (Finset.univ.filter fun c : Fin k → F => c ≠ 0)
          (fun c => by simp)
          (fun c => Nat.card F ^ (n - (∑ j : Fin k, c j • Z ^ (j : ℕ)).rank))]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hc : c = 0 <;> simp [hc]

/-- The one-sided count for any matrix and any `B`, in terms of the left kernel of `B`. -/
theorem one_sided_bound_rank_ker {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n k : ℕ}
    (Z : Matrix (Fin n) (Fin n) F) (B : Matrix (Fin n) (Fin k) F) :
    (Nat.card F - 1) * Nat.card {s : Fin n → F // (sketchMatrix Z B s).det = 0}
      ≤ rankWeight Z k * Nat.card (LinearMap.ker Bᵀ.mulVecLin) := by
  have h2 : Nat.card {s : Fin n → F // (sketchMatrix Z B s).det = 0}
      ≤ Nat.card {h : Fin n → F //
          ∃ c : Fin k → F, c ≠ 0 ∧ seedOp Z c h ∈ LinearMap.ker Bᵀ.mulVecLin} := by
    refine Nat.card_le_card_of_injective (fun s => ⟨s.1, ?_⟩) ?_
    · obtain ⟨c, hc, h⟩ := exists_coeff_of_det_eq_zero Z B s.1 s.2
      refine ⟨c, hc, ?_⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
      exact h
    · intro s t hst
      exact Subtype.ext (congrArg (fun y => (y.1 : Fin n → F)) hst)
  exact le_trans (Nat.mul_le_mul_left _ h2) (card_bad_seedOp_le Z _)

/-- **Counting lemma, rank form (Theorem 7).**  For any matrix `Z` and any `B` of rank `k`,
`(q - 1)` times the number of seeds with `det (O_k(Z, s) B) = 0` is at most
`q^(n-k)` times the sum, over nonzero coefficient vectors `c` of length `k`, of
`q^(n - rank p_c(Z))`, where `p_c(Z) = ∑ c_j Z^j`. -/
theorem one_sided_bound_rank {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n k : ℕ}
    (Z : Matrix (Fin n) (Fin n) F) (B : Matrix (Fin n) (Fin k) F)
    (hB : Function.Surjective (fun v : Fin n → F => v ᵥ* B)) :
    (Nat.card F - 1) * Nat.card {s : Fin n → F // (sketchMatrix Z B s).det = 0}
      ≤ rankWeight Z k * Nat.card F ^ (n - k) := by
  have h := one_sided_bound_rank_ker Z B
  rwa [card_left_kernel B hB] at h

/-- **Two-sided count for arbitrary matrices (Theorem 8 (i)).**  If `A` has rank at least `k`,
then `(q - 1)` times the number of pairs of seeds with
`det (O_k(Z, s) A O_k(Z', s')ᵀ) = 0` is at most
`q^n q^(n-k)` times the sum of the weights of `Z` and `Z'`. -/
theorem two_sided_bound_rank {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n k : ℕ}
    (Z Z' A : Matrix (Fin n) (Fin n) F) (hA : k ≤ A.rank) :
    (Nat.card F - 1) * Nat.card {p : (Fin n → F) × (Fin n → F) //
        (twoSided (k := k) Z A Z' p.1 p.2).det = 0}
      ≤ Nat.card F ^ n * Nat.card F ^ (n - k) * (rankWeight Z k + rankWeight Z' k) := by
  classical
  have hQ : 0 < Nat.card F := Nat.card_pos
  -- (i) few second seeds are bad
  have hbad : (Nat.card F - 1) * Nat.card {s' : Fin n → F // BadSecond k A Z' s'}
      ≤ rankWeight Z' k * Nat.card F ^ (n - k) := by
    have h1 := card_bad_seedOp_le (k := k) Z' (LinearMap.ker A.mulVecLin)
    rw [card_ker_mulVecLin] at h1
    exact le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hQ (by omega)))
  -- (ii) the fibre over one second seed
  have hfib : ∀ s' : Fin n → F,
      (Nat.card F - 1) * Nat.card {s : Fin n → F // (twoSided (k := k) Z A Z' s s').det = 0}
        ≤ (if BadSecond k A Z' s' then (Nat.card F - 1) * Nat.card F ^ n else 0)
          + rankWeight Z k * Nat.card F ^ (n - k) := by
    intro s'
    by_cases hb : BadSecond k A Z' s'
    · simp only [hb, ↓reduceIte]
      refine le_trans (Nat.mul_le_mul_left _ ?_) (Nat.le_add_right _ _)
      have h4 : Nat.card {s : Fin n → F // (twoSided (k := k) Z A Z' s s').det = 0}
          ≤ Nat.card (Fin n → F) := Nat.card_le_card_of_injective _ Subtype.val_injective
      rwa [Nat.card_fun, Nat.card_fin] at h4
    · simp only [hb, ↓reduceIte, zero_add]
      have h2 := one_sided_bound_rank_ker Z (secondSide A Z' s' : Matrix (Fin n) (Fin k) F)
      rwa [card_ker_mulVecLin, rank_secondSide_transpose A Z' s' hb] at h2
  -- (iii) sum over the second seed
  have hsum : Nat.card {p : (Fin n → F) × (Fin n → F) //
        (twoSided (k := k) Z A Z' p.1 p.2).det = 0}
      = ∑ s' : Fin n → F,
          Nat.card {s : Fin n → F // (twoSided (k := k) Z A Z' s s').det = 0} := by
    refine (Nat.card_congr ?_).trans (Nat.card_sigma
      (β := fun s' : Fin n → F => {s : Fin n → F // (twoSided (k := k) Z A Z' s s').det = 0}))
    exact
      { toFun := fun p => ⟨p.1.2, ⟨p.1.1, p.2⟩⟩
        invFun := fun q => ⟨(q.2.1, q.1), q.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hconst : ∑ _s' : Fin n → F, rankWeight Z k * Nat.card F ^ (n - k)
      = Nat.card F ^ n * (rankWeight Z k * Nat.card F ^ (n - k)) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      Nat.card_fun, Nat.card_fin]
  rw [hsum, Finset.mul_sum]
  calc ∑ s' : Fin n → F, (Nat.card F - 1)
          * Nat.card {s : Fin n → F // (twoSided (k := k) Z A Z' s s').det = 0}
      ≤ ∑ s' : Fin n → F,
          ((if BadSecond k A Z' s' then (Nat.card F - 1) * Nat.card F ^ n else 0)
            + rankWeight Z k * Nat.card F ^ (n - k)) :=
        Finset.sum_le_sum fun s' _ => hfib s'
    _ = Nat.card {s' : Fin n → F // BadSecond k A Z' s'} * ((Nat.card F - 1) * Nat.card F ^ n)
          + Nat.card F ^ n * (rankWeight Z k * Nat.card F ^ (n - k)) := by
        rw [Finset.sum_add_distrib, sum_ite_const_eq, hconst]
    _ ≤ Nat.card F ^ n * Nat.card F ^ (n - k) * (rankWeight Z k + rankWeight Z' k) := by
        have h5 := Nat.mul_le_mul_right (Nat.card F ^ n) hbad
        nlinarith [h5]

/-! ### Recursions with a cyclic row vector: the bound through `gcd(p, chi)` -/

/-- For a matrix with a cyclic row vector and a nonzero polynomial `g`, the matrix `g(Z)` has
rank at least `n - deg g`. -/
theorem le_rank_aeval_of_cyclic {K : Type*} [Field K] {n : ℕ} (Z : Matrix (Fin n) (Fin n) K)
    (e : Fin n → K) (he : LinearIndependent K fun j : Fin n => e ᵥ* Z ^ (j : ℕ))
    {g : K[X]} (hg : g ≠ 0) : n - g.natDegree ≤ (aeval Z g).rank := by
  classical
  rcases Nat.eq_zero_or_pos (n - g.natDegree) with h0 | hpos
  · omega
  -- the rows `e Z^j g(Z)` for `j < n - deg g`
  have hli : LinearIndependent K fun j : Fin (n - g.natDegree) =>
      (e ᵥ* Z ^ (j : ℕ)) ᵥ* aeval Z g := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    -- the combination is `e r(Z)` with `r = q g` of degree below `n`
    have hq : aeval Z (Polynomial.ofFn (n - g.natDegree) a * g)
        = (∑ j : Fin (n - g.natDegree), a j • Z ^ (j : ℕ)) * aeval Z g := by
      rw [map_mul, aeval_ofFn]
    have hsum : e ᵥ* aeval Z (Polynomial.ofFn (n - g.natDegree) a * g) = 0 := by
      rw [hq, ← Matrix.vecMul_vecMul, Matrix.vecMul_sum, Matrix.sum_vecMul]
      simpa [Matrix.vecMul_smul, Matrix.smul_vecMul] using ha
    have hdeg : (Polynomial.ofFn (n - g.natDegree) a * g).natDegree < n := by
      have h1 := Polynomial.natDegree_mul_le (p := Polynomial.ofFn (n - g.natDegree) a) (q := g)
      have h2 := Polynomial.ofFn_natDegree_lt (Nat.one_le_iff_ne_zero.mpr hpos.ne') a
      omega
    rw [Polynomial.aeval_eq_sum_range' hdeg, Matrix.vecMul_sum] at hsum
    simp only [Matrix.vecMul_smul] at hsum
    rw [← Fin.sum_univ_eq_sum_range
      (fun i => (Polynomial.ofFn (n - g.natDegree) a * g).coeff i • (e ᵥ* Z ^ i)) n] at hsum
    have hcoeff := Fintype.linearIndependent_iff.mp he
      (fun i : Fin n => (Polynomial.ofFn (n - g.natDegree) a * g).coeff i) hsum
    have hzero : Polynomial.ofFn (n - g.natDegree) a * g = 0 := by
      ext i
      rw [Polynomial.coeff_zero]
      rcases Nat.lt_or_ge i n with hi | hi
      · exact hcoeff ⟨i, hi⟩
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg hi)
    have hq0 : Polynomial.ofFn (n - g.natDegree) a = 0 :=
      (mul_eq_zero.mp hzero).resolve_right hg
    intro j
    have h3 := Polynomial.injective_ofFn (R := K) (n - g.natDegree)
      (hq0.trans (map_zero (Polynomial.ofFn (n - g.natDegree))).symm)
    exact congrFun h3 j
  -- these rows lie in the range of `s ↦ s g(Z)`, whose dimension is the rank
  have hspan : Submodule.span K (Set.range fun j : Fin (n - g.natDegree) =>
      (e ᵥ* Z ^ (j : ℕ)) ᵥ* aeval Z g) ≤ LinearMap.range (aeval Z g)ᵀ.mulVecLin := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨e ᵥ* Z ^ (j : ℕ), by rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose]⟩
  have h4 := Submodule.finrank_mono hspan
  rw [finrank_span_eq_card hli, Fintype.card_fin] at h4
  rw [← Matrix.rank_transpose, ← Matrix.finrank_range_mulVecLin]
  exact h4

/-- For a matrix with a cyclic row vector, `n - rank p(Z)` is at most the degree of
`gcd(p, chi)`, where `chi` is the characteristic polynomial. -/
theorem sub_rank_aeval_le_natDegree_gcd {K : Type*} [Field K] [DecidableEq K] {n : ℕ}
    (Z : Matrix (Fin n) (Fin n) K) (e : Fin n → K)
    (he : LinearIndependent K fun j : Fin n => e ᵥ* Z ^ (j : ℕ)) (p : K[X]) :
    n - (aeval Z p).rank ≤ (EuclideanDomain.gcd p Z.charpoly).natDegree := by
  have hchi : Z.charpoly ≠ 0 := (Matrix.charpoly_monic Z).ne_zero
  have hg : EuclideanDomain.gcd p Z.charpoly ≠ 0 := by
    intro h
    exact hchi ((EuclideanDomain.gcd_eq_zero_iff.mp h).2)
  have h1 := le_rank_aeval_of_cyclic Z e he hg
  -- `g(Z) = a(Z) p(Z)` by Bézout, because `chi(Z) = 0`
  have h2 : aeval Z (EuclideanDomain.gcd p Z.charpoly)
      = aeval Z (EuclideanDomain.gcdA p Z.charpoly) * aeval Z p := by
    conv_lhs => rw [EuclideanDomain.gcd_eq_gcd_ab p Z.charpoly,
      mul_comm p (EuclideanDomain.gcdA p Z.charpoly)]
    rw [map_add, map_mul, map_mul, Matrix.aeval_self_charpoly, zero_mul, add_zero]
  have h3 : (aeval Z (EuclideanDomain.gcd p Z.charpoly)).rank ≤ (aeval Z p).rank := by
    rw [h2]
    exact Matrix.rank_mul_le_right _ _
  omega

/-- **Counting lemma, `gcd` form (Theorem 7).**  Let `Z` have a cyclic row vector, with
characteristic polynomial `chi`, and let `B` have rank `k`.  Then `(q - 1)` times the number of
seeds with `det (O_k(Z, s) B) = 0` is at most `q^(n-k)` times the sum, over nonzero polynomials `p`
of degree below `k`, of `q^(deg gcd(p, chi))`.  Grouping the polynomials by `gcd(p, chi)` gives the
sum over the divisors of `chi` in the written statement. -/
theorem one_sided_bound_gcd {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n k : ℕ}
    (Z : Matrix (Fin n) (Fin n) F) (e : Fin n → F)
    (he : LinearIndependent F fun j : Fin n => e ᵥ* Z ^ (j : ℕ))
    (B : Matrix (Fin n) (Fin k) F)
    (hB : Function.Surjective (fun v : Fin n → F => v ᵥ* B)) :
    (Nat.card F - 1) * Nat.card {s : Fin n → F // (sketchMatrix Z B s).det = 0}
      ≤ (∑ c : Fin k → F, if c = 0 then 0
            else Nat.card F ^ (EuclideanDomain.gcd (Polynomial.ofFn k c) Z.charpoly).natDegree)
          * Nat.card F ^ (n - k) := by
  refine le_trans (one_sided_bound_rank Z B hB) (Nat.mul_le_mul_right _ ?_)
  rw [rankWeight]
  refine Finset.sum_le_sum fun c _ => ?_
  by_cases hc : c = 0
  · simp [hc]
  · simp only [hc, ↓reduceIte]
    refine Nat.pow_le_pow_right Nat.card_pos ?_
    have h := sub_rank_aeval_le_natDegree_gcd Z e he (Polynomial.ofFn k c)
    rwa [aeval_ofFn] at h

end OrbitSketch
