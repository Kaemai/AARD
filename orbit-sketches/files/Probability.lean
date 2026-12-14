/-
Probability bounds for rank preservation with seeds drawn from a finite set `S` of a field
(Theorem 6).  The polynomial statements of `Minors.lean` are combined with the Schwartz-Zippel
lemma of Mathlib.  All bounds are stated as counts, with denominators cleared.
-/
import OrbitSketch.Minors
import OrbitSketch.TwoSided
import Mathlib.Algebra.MvPolynomial.SchwartzZippel

open MvPolynomial Finset Matrix

namespace OrbitSketch

variable {K : Type*} [Field K] {n k : ℕ}

/-! ### The sketch matrix, its evaluation and its degree -/

/-- `sketchMatrix Z B s` is the product `O_k(Z, s) * B`. -/
theorem sketchMatrix_eq_sketchRows_mul (Z : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin k) K)
    (s : Fin n → K) : sketchMatrix Z B s = sketchRows Z s k * B := by
  refine Matrix.ext fun j b => ?_
  simp only [sketchMatrix, sketchRows, Matrix.of_apply]
  rw [← Matrix.vecMul_vecMul]
  rfl

/-- The second factor of the two-sided matrix is `A * O_k(Z', s')ᵀ`. -/
theorem secondSide_eq_mul_transpose (A Z' : Matrix (Fin n) (Fin n) K) (s' : Fin n → K) :
    (secondSide A Z' s' : Matrix (Fin n) (Fin k) K) = A * (sketchRows Z' s' k)ᵀ :=
  rfl

theorem map_sketchRows {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (Z : Matrix (Fin n) (Fin n) A) (s : Fin n → A) (k : ℕ) :
    (sketchRows Z s k).map φ = sketchRows (Z.map φ) (φ ∘ s) k := by
  refine Matrix.ext fun a l => ?_
  have hpow : (Z.map φ) ^ (a : ℕ) = (Z ^ (a : ℕ)).map φ := by
    rw [← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply]
  simp only [sketchRows, Matrix.map_apply, Matrix.of_apply]
  rw [hpow, RingHom.map_vecMul]

/-- Evaluating the generic determinant at a seed gives the determinant for that seed. -/
theorem eval_det_sketchRows_mul (Z : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin k) K)
    (f : Fin n → K) :
    eval f (sketchRows (Z.map C) (fun i => (X i : MvPolynomial (Fin n) K)) k * B.map C).det
      = (sketchRows Z f k * B).det := by
  have h1 : ((eval f : MvPolynomial (Fin n) K →+* K)).mapMatrix
      (sketchRows (Z.map C) (fun i => (X i : MvPolynomial (Fin n) K)) k * B.map C)
        = sketchRows Z f k * B := by
    rw [RingHom.mapMatrix_apply, Matrix.map_mul, map_sketchRows]
    have hZ : (Z.map (C : K →+* MvPolynomial (Fin n) K)).map (eval f) = Z := by
      ext i j
      simp
    have hX : ((eval f : MvPolynomial (Fin n) K →+* K) ∘ fun i => (X i : MvPolynomial (Fin n) K))
        = f := by
      funext i
      simp
    have hB : (B.map (C : K →+* MvPolynomial (Fin n) K)).map (eval f) = B := by
      ext i j
      simp
    rw [hZ, hX, hB]
  rw [RingHom.map_det, h1]

/-- A `k × k` determinant whose entries have total degree at most one has total degree at most
`k`. -/
theorem totalDegree_det_le_of_entries {σ : Type*} (M : Matrix (Fin k) (Fin k) (MvPolynomial σ K))
    (h : ∀ a b, (M a b).totalDegree ≤ 1) : M.det.totalDegree ≤ k := by
  rw [Matrix.det_apply']
  refine totalDegree_finsetSum_le fun τ _ => ?_
  refine le_trans (totalDegree_mul _ _) ?_
  have h1 : (((Equiv.Perm.sign τ : ℤ) : MvPolynomial σ K)).totalDegree = 0 := by
    rw [← map_intCast (C : K →+* MvPolynomial σ K), totalDegree_C]
  have h2 : (∏ i, M (τ i) i).totalDegree ≤ k := by
    refine le_trans (totalDegree_finsetProd _ _) ?_
    calc ∑ i, (M (τ i) i).totalDegree ≤ ∑ _i : Fin k, 1 :=
          Finset.sum_le_sum fun i _ => h (τ i) i
      _ = k := by simp
  omega

/-- The generic determinant has total degree at most `k`. -/
theorem totalDegree_det_sketchRows_mul_le (Z : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin n) (Fin k) K) :
    (sketchRows (Z.map C) (fun i => (X i : MvPolynomial (Fin n) K)) k * B.map C).det.totalDegree
      ≤ k := by
  refine totalDegree_det_le_of_entries _ fun a b => ?_
  have hpow : (Z.map (C : K →+* MvPolynomial (Fin n) K)) ^ (a : ℕ) = (Z ^ (a : ℕ)).map C := by
    rw [← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply]
  rw [Matrix.mul_apply]
  refine totalDegree_finsetSum_le fun l _ => ?_
  refine le_trans (totalDegree_mul _ _) ?_
  have h1 : (sketchRows (Z.map C) (fun i => (X i : MvPolynomial (Fin n) K)) k a l).totalDegree
      ≤ 1 := by
    change (∑ i, (X i : MvPolynomial (Fin n) K) * ((Z.map C) ^ (a : ℕ)) i l).totalDegree ≤ 1
    rw [hpow]
    refine totalDegree_finsetSum_le fun i _ => ?_
    refine le_trans (totalDegree_mul _ _) ?_
    rw [Matrix.map_apply, totalDegree_C, totalDegree_X]
  have h2 : ((B.map (C : K →+* MvPolynomial (Fin n) K)) l b).totalDegree = 0 := by
    rw [Matrix.map_apply, totalDegree_C]
  omega

/-! ### One-sided bound -/

/-- **One-sided bound.**  Let `Z` have a cyclic row vector and let `B` have rank `k`.  Draw each
seed entry from a finite set `S`.  Among the `|S|^n` seeds, at most `k |S|^(n-1)` make
`O_k(Z, s) B` singular: the failure probability is at most `k / |S|`. -/
theorem one_sided_schwartz_zippel [DecidableEq K] (Z : Matrix (Fin n) (Fin n) K) (e : Fin n → K)
    (he : LinearIndependent K fun j : Fin n => e ᵥ* Z ^ (j : ℕ))
    (B : Matrix (Fin n) (Fin k) K) (hB : ∃ D : Matrix (Fin k) (Fin n) K, (D * B).det ≠ 0)
    (S : Finset K) :
    #{f ∈ Fintype.piFinset fun _ : Fin n => S | (sketchMatrix Z B f).det = 0} * #S
      ≤ k * #S ^ n := by
  rcases Nat.eq_zero_or_pos (#S) with h0 | hpos
  · simp [h0]
  have hp := det_sketchRows_mul_ne_zero Z e he B hB
  have h := schwartz_zippel_totalDegree hp S
  simp only [eval_det_sketchRows_mul] at h
  have hdeg : ((sketchRows (Z.map C) (fun i => (X i : MvPolynomial (Fin n) K)) k * B.map C).det.totalDegree
      : ℚ≥0) ≤ k := by
    exact_mod_cast totalDegree_det_sketchRows_mul_le Z B
  have h2 : (#{f ∈ Fintype.piFinset fun _ : Fin n => S | (sketchRows Z f k * B).det = 0} : ℚ≥0)
      / (#S : ℚ≥0) ^ n ≤ (k : ℚ≥0) / #S :=
    le_trans h (by gcongr)
  have hS : (0 : ℚ≥0) < #S := by exact_mod_cast hpos
  rw [div_le_div_iff₀ (pow_pos hS n) hS] at h2
  simp only [sketchMatrix_eq_sketchRows_mul]
  exact_mod_cast h2

/-! ### Two-sided bound -/

/-- If `P * A * Q` is nonsingular for some `P` and `Q` of order `r`, the same holds at every
order `k ≤ r`.  The hypothesis says that `A` has rank at least `r`. -/
theorem exists_det_ne_zero_of_le {r : ℕ} (hk : k ≤ r) (A : Matrix (Fin n) (Fin n) K)
    (h : ∃ (P : Matrix (Fin r) (Fin n) K) (Q : Matrix (Fin n) (Fin r) K), (P * A * Q).det ≠ 0) :
    ∃ (P : Matrix (Fin k) (Fin n) K) (Q : Matrix (Fin n) (Fin k) K), (P * A * Q).det ≠ 0 := by
  obtain ⟨P, Q, hPQ⟩ := h
  have hunit : IsUnit (P * A * Q).det := isUnit_iff_ne_zero.mpr hPQ
  have hEE : ((1 : Matrix (Fin r) (Fin r) K).submatrix (Fin.castLE hk) id)
      * ((1 : Matrix (Fin r) (Fin r) K).submatrix (Fin.castLE hk) id)ᵀ = 1 := by
    have h3 : ((1 : Matrix (Fin r) (Fin r) K).submatrix (Fin.castLE hk) id)ᵀ
        = (1 : Matrix (Fin r) (Fin r) K).submatrix id (Fin.castLE hk) := by
      rw [Matrix.transpose_submatrix, Matrix.transpose_one]
    have h4 := Matrix.submatrix_mul_equiv (1 : Matrix (Fin r) (Fin r) K)
      (1 : Matrix (Fin r) (Fin r) K) (Fin.castLE hk) (Equiv.refl (Fin r)) (Fin.castLE hk)
    rw [Matrix.mul_one, Matrix.submatrix_one _ (Fin.castLE_injective hk)] at h4
    rw [h3]
    exact h4
  refine ⟨(1 : Matrix (Fin r) (Fin r) K).submatrix (Fin.castLE hk) id * (P * A * Q)⁻¹ * P,
    Q * ((1 : Matrix (Fin r) (Fin r) K).submatrix (Fin.castLE hk) id)ᵀ, ?_⟩
  have h1 : (1 : Matrix (Fin r) (Fin r) K).submatrix (Fin.castLE hk) id * (P * A * Q)⁻¹ * P * A *
      (Q * ((1 : Matrix (Fin r) (Fin r) K).submatrix (Fin.castLE hk) id)ᵀ)
      = (1 : Matrix (Fin r) (Fin r) K).submatrix (Fin.castLE hk) id *
          ((P * A * Q)⁻¹ * (P * A * Q)) *
          ((1 : Matrix (Fin r) (Fin r) K).submatrix (Fin.castLE hk) id)ᵀ := by
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.nonsing_inv_mul _ hunit, Matrix.mul_one, hEE, Matrix.det_one]
  exact one_ne_zero

/-- **Two-sided bound for one order.**  Let `Z` and `Z'` have cyclic row vectors and let `A` have
rank at least `k`.  Draw the entries of both seeds from a finite set `S`.  Among the
`|S|^n |S|^n` pairs of seeds, at most `2k |S|^(2n-1)` make `O_k(Z, s) A O_k(Z', s')ᵀ` singular:
the failure probability is at most `2k / |S|`. -/
theorem two_sided_schwartz_zippel [DecidableEq K] (Z Z' : Matrix (Fin n) (Fin n) K)
    (e e' : Fin n → K) (he : LinearIndependent K fun j : Fin n => e ᵥ* Z ^ (j : ℕ))
    (he' : LinearIndependent K fun j : Fin n => e' ᵥ* Z' ^ (j : ℕ))
    (A : Matrix (Fin n) (Fin n) K)
    (hA : ∃ (P : Matrix (Fin k) (Fin n) K) (Q : Matrix (Fin n) (Fin k) K), (P * A * Q).det ≠ 0)
    (S : Finset K) :
    #{p ∈ (Fintype.piFinset fun _ : Fin n => S) ×ˢ (Fintype.piFinset fun _ : Fin n => S) |
        (twoSided (k := k) Z A Z' p.1 p.2).det = 0} * #S ≤ 2 * k * (#S ^ n * #S ^ n) := by
  obtain ⟨P, Q, hPQ⟩ := hA
  have hcardSn : #(Fintype.piFinset fun _ : Fin n => S) = #S ^ n := by
    rw [Fintype.card_piFinset]
    simp
  -- second seeds for which `A * O_k(Z', s')ᵀ` may lose rank
  have hBadcard : #{s' ∈ Fintype.piFinset fun _ : Fin n => S |
      (sketchMatrix Z' ((P * A)ᵀ) s').det = 0} * #S ≤ k * #S ^ n :=
    one_sided_schwartz_zippel Z' e' he' ((P * A)ᵀ)
      ⟨Qᵀ, by rw [← Matrix.transpose_mul, Matrix.det_transpose]; exact hPQ⟩ S
  -- for every other second seed, the first seed fails rarely
  have hgood : ∀ s' : Fin n → K, (sketchMatrix Z' ((P * A)ᵀ) s').det ≠ 0 →
      #{s ∈ Fintype.piFinset fun _ : Fin n => S | (twoSided (k := k) Z A Z' s s').det = 0} * #S
        ≤ k * #S ^ n := by
    intro s' h1
    have hdet : (P * secondSide A Z' s').det ≠ 0 := by
      rw [sketchMatrix_eq_sketchRows_mul, ← Matrix.det_transpose, Matrix.transpose_mul,
        Matrix.transpose_transpose] at h1
      rwa [secondSide_eq_mul_transpose, ← Matrix.mul_assoc]
    exact one_sided_schwartz_zippel Z e he (secondSide A Z' s') ⟨P, hdet⟩ S
  -- count the pairs through the second seed
  have hcount : #{p ∈ (Fintype.piFinset fun _ : Fin n => S) ×ˢ (Fintype.piFinset fun _ : Fin n => S) |
        (twoSided (k := k) Z A Z' p.1 p.2).det = 0}
      = ∑ s' ∈ Fintype.piFinset fun _ : Fin n => S,
          #{s ∈ Fintype.piFinset fun _ : Fin n => S | (twoSided (k := k) Z A Z' s s').det = 0} := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [Finset.card_filter]
  rw [hcount, Finset.sum_mul]
  have hsplit : ∑ s' ∈ Fintype.piFinset fun _ : Fin n => S,
        #{s ∈ Fintype.piFinset fun _ : Fin n => S | (twoSided (k := k) Z A Z' s s').det = 0} * #S
      ≤ ∑ s' ∈ Fintype.piFinset fun _ : Fin n => S,
          (if (sketchMatrix Z' ((P * A)ᵀ) s').det = 0 then #S ^ n * #S else k * #S ^ n) := by
    refine Finset.sum_le_sum fun s' _ => ?_
    by_cases hb : (sketchMatrix Z' ((P * A)ᵀ) s').det = 0
    · simp only [hb, ↓reduceIte]
      refine Nat.mul_le_mul_right _ ?_
      rw [← hcardSn]
      exact Finset.card_filter_le _ _
    · simp only [hb, ↓reduceIte]
      exact hgood s' hb
  refine le_trans hsplit ?_
  rw [Finset.sum_ite]
  simp only [Finset.sum_const, smul_eq_mul]
  have hf2 : #{s' ∈ Fintype.piFinset fun _ : Fin n => S |
      ¬ (sketchMatrix Z' ((P * A)ᵀ) s').det = 0} ≤ #S ^ n := by
    rw [← hcardSn]
    exact Finset.card_filter_le _ _
  calc #{s' ∈ Fintype.piFinset fun _ : Fin n => S | (sketchMatrix Z' ((P * A)ᵀ) s').det = 0}
          * (#S ^ n * #S)
        + #{s' ∈ Fintype.piFinset fun _ : Fin n => S | ¬ (sketchMatrix Z' ((P * A)ᵀ) s').det = 0}
          * (k * #S ^ n)
      = (#{s' ∈ Fintype.piFinset fun _ : Fin n => S | (sketchMatrix Z' ((P * A)ᵀ) s').det = 0}
          * #S) * #S ^ n
        + #{s' ∈ Fintype.piFinset fun _ : Fin n => S | ¬ (sketchMatrix Z' ((P * A)ᵀ) s').det = 0}
          * (k * #S ^ n) := by ring
    _ ≤ (k * #S ^ n) * #S ^ n + #S ^ n * (k * #S ^ n) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hBadcard) (Nat.mul_le_mul_right _ hf2)
    _ = 2 * k * (#S ^ n * #S ^ n) := by ring

theorem sum_two_mul_succ (r : ℕ) : ∑ i : Fin r, 2 * ((i : ℕ) + 1) = r * (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

/-- **All leading minors (Theorem 6).**  Let `Z` and `Z'` have cyclic row vectors and let `A` have
rank at least `r`.  Draw the entries of both seeds from a finite set `S`.  The pairs of seeds for
which some leading minor of order `1, ..., r` of `O_n(Z, s) A O_n(Z', s')ᵀ` vanishes number at
most `r (r + 1) |S|^(2n-1)`: all these minors are nonzero with probability at least
`1 - r (r + 1) / |S|`. -/
theorem leading_minors_schwartz_zippel [DecidableEq K] (Z Z' : Matrix (Fin n) (Fin n) K)
    (e e' : Fin n → K) (he : LinearIndependent K fun j : Fin n => e ᵥ* Z ^ (j : ℕ))
    (he' : LinearIndependent K fun j : Fin n => e' ᵥ* Z' ^ (j : ℕ))
    (A : Matrix (Fin n) (Fin n) K) {r : ℕ}
    (hA : ∃ (P : Matrix (Fin r) (Fin n) K) (Q : Matrix (Fin n) (Fin r) K), (P * A * Q).det ≠ 0)
    (S : Finset K) :
    #{p ∈ (Fintype.piFinset fun _ : Fin n => S) ×ˢ (Fintype.piFinset fun _ : Fin n => S) |
        ∃ i : Fin r, (twoSided (k := (i : ℕ) + 1) Z A Z' p.1 p.2).det = 0} * #S
      ≤ r * (r + 1) * (#S ^ n * #S ^ n) := by
  have hone : ∀ i : Fin r,
      #{p ∈ (Fintype.piFinset fun _ : Fin n => S) ×ˢ (Fintype.piFinset fun _ : Fin n => S) |
        (twoSided (k := (i : ℕ) + 1) Z A Z' p.1 p.2).det = 0} * #S
      ≤ 2 * ((i : ℕ) + 1) * (#S ^ n * #S ^ n) := fun i =>
    two_sided_schwartz_zippel Z Z' e e' he he' A (exists_det_ne_zero_of_le i.2 A hA) S
  have hunion :
      #{p ∈ (Fintype.piFinset fun _ : Fin n => S) ×ˢ (Fintype.piFinset fun _ : Fin n => S) |
        ∃ i : Fin r, (twoSided (k := (i : ℕ) + 1) Z A Z' p.1 p.2).det = 0}
      ≤ ∑ i : Fin r,
        #{p ∈ (Fintype.piFinset fun _ : Fin n => S) ×ˢ (Fintype.piFinset fun _ : Fin n => S) |
          (twoSided (k := (i : ℕ) + 1) Z A Z' p.1 p.2).det = 0} := by
    refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
    intro p hp
    obtain ⟨hmem, i, hi⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hmem, hi⟩⟩
  calc _ ≤ (∑ i : Fin r,
        #{p ∈ (Fintype.piFinset fun _ : Fin n => S) ×ˢ (Fintype.piFinset fun _ : Fin n => S) |
          (twoSided (k := (i : ℕ) + 1) Z A Z' p.1 p.2).det = 0}) * #S :=
        Nat.mul_le_mul_right _ hunion
    _ = ∑ i : Fin r,
        #{p ∈ (Fintype.piFinset fun _ : Fin n => S) ×ˢ (Fintype.piFinset fun _ : Fin n => S) |
          (twoSided (k := (i : ℕ) + 1) Z A Z' p.1 p.2).det = 0} * #S := Finset.sum_mul _ _ _
    _ ≤ ∑ i : Fin r, 2 * ((i : ℕ) + 1) * (#S ^ n * #S ^ n) :=
        Finset.sum_le_sum fun i _ => hone i
    _ = r * (r + 1) * (#S ^ n * #S ^ n) := by
        rw [← Finset.sum_mul, sum_two_mul_succ]

end OrbitSketch
