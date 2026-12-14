/-
Orbit sketches. Part 4: the two-sided bound (K12, no-small-factor case).

For seeds `s`, `s'` the matrix `O_k(Z, s) · A · O_k(Z', s')ᵀ` has entries
`(s Z^i) · A · (s' Z'^j)ᵀ`. If `A` has rank at least `k` and neither matrix has a factor of
degree below `k`, then

  (q - 1) * #{(s, s') : det = 0}  ≤  2 * (q^k - 1) * q^(n-k) * q^n,

that is, the minor of order `k` vanishes with probability at most `2 (1 - q^(-k)) / (q - 1)`.

Proof, as in the paper argument: a second seed is bad if `A · O_k(Z', s')ᵀ` loses rank; few second
seeds are bad (counting lemma for `Z'`); for a good second seed the columns of
`A · O_k(Z', s')ᵀ` span a `k`-dimensional input subspace, and few first seeds are bad for it
(counting lemma for `Z`).
-/
import OrbitSketch.Sketch

open Matrix Module Polynomial

namespace OrbitSketch

/-- The seed operator `h ↦ h · (Σ_j c_j Z^j)`. -/
def seedOp {F : Type*} [Semiring F] {n k : ℕ} (Z : Matrix (Fin n) (Fin n) F) (c : Fin k → F)
    (h : Fin n → F) : Fin n → F :=
  h ᵥ* (∑ j : Fin k, c j • Z ^ (j : ℕ))

theorem seedOp_smul {F : Type*} [CommRing F] {n k : ℕ} (Z : Matrix (Fin n) (Fin n) F) (u : F)
    (c : Fin k → F) (h : Fin n → F) : seedOp Z (u • c) h = u • seedOp Z c h := by
  unfold seedOp
  have hsum : (∑ j : Fin k, (u • c) j • Z ^ (j : ℕ)) = u • ∑ j : Fin k, c j • Z ^ (j : ℕ) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]
  rw [hsum, Matrix.vecMul_smul]

theorem seedOp_bijective {F : Type*} [Field F] {n k : ℕ} (Z : Matrix (Fin n) (Fin n) F)
    (hZ : ∀ c : Fin k → F, c ≠ 0 → IsUnit (∑ j : Fin k, c j • Z ^ (j : ℕ)))
    (c : Fin k → F) (hc : c ≠ 0) : Function.Bijective (seedOp Z c) := by
  obtain ⟨u, hu⟩ := hZ c hc
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun h => h ᵥ* (↑u⁻¹ : Matrix (Fin n) (Fin n) F), fun h => ?_, fun h => ?_⟩
  · show (h ᵥ* (∑ j : Fin k, c j • Z ^ (j : ℕ))) ᵥ* (↑u⁻¹ : Matrix (Fin n) (Fin n) F) = h
    rw [← hu, Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
  · show (h ᵥ* (↑u⁻¹ : Matrix (Fin n) (Fin n) F)) ᵥ* (∑ j : Fin k, c j • Z ^ (j : ℕ)) = h
    rw [← hu, Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one]

/-- The kernel of an `m × n` matrix over a field with `q` elements has `q^(n - rank)` elements. -/
theorem card_ker_mulVecLin {F : Type*} [Field F] [Finite F] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F) :
    Nat.card (LinearMap.ker M.mulVecLin) = Nat.card F ^ (n - M.rank) := by
  classical
  cases nonempty_fintype F
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fin_fun] at hrn
  have : Fintype (LinearMap.ker M.mulVecLin) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker M.mulVecLin)]
  congr 1
  omega

/-- The basis matrix produced by the second seed: column `j` is `A · (s' Z'^j)ᵀ`. -/
def secondSide {F : Type*} [Semiring F] {n k : ℕ} (A Z' : Matrix (Fin n) (Fin n) F)
    (s' : Fin n → F) : Matrix (Fin n) (Fin k) F :=
  Matrix.of fun l j => (A *ᵥ (s' ᵥ* Z' ^ (j : ℕ))) l

/-- `O_k(Z, s) · A · O_k(Z', s')ᵀ` as a `k × k` matrix. -/
def twoSided {F : Type*} [Semiring F] {n k : ℕ} (Z A Z' : Matrix (Fin n) (Fin n) F)
    (s s' : Fin n → F) : Matrix (Fin k) (Fin k) F :=
  sketchMatrix Z (secondSide A Z' s') s

/-- The entries of the two-sided matrix are `(s Z^i) · A · (s' Z'^j)ᵀ`. -/
theorem twoSided_apply {F : Type*} [CommRing F] {n k : ℕ} (Z A Z' : Matrix (Fin n) (Fin n) F)
    (s s' : Fin n → F) (i j : Fin k) :
    twoSided Z A Z' s s' i j = (s ᵥ* Z ^ (i : ℕ)) ⬝ᵥ (A *ᵥ (s' ᵥ* Z' ^ (j : ℕ))) := by
  show (s ᵥ* (Z ^ (i : ℕ) * secondSide A Z' s')) j = _
  rw [← Matrix.vecMul_vecMul]
  rfl

/-- A combination of the columns of `secondSide` is `A` applied to the second seed pushed
through a polynomial in `Z'`. -/
theorem secondSide_mulVec {F : Type*} [CommRing F] {n k : ℕ} (A Z' : Matrix (Fin n) (Fin n) F)
    (s' : Fin n → F) (c : Fin k → F) :
    secondSide A Z' s' *ᵥ c = A *ᵥ seedOp Z' c s' := by
  unfold seedOp
  rw [Matrix.vecMul_sum, Matrix.mulVec_sum]
  funext l
  rw [Finset.sum_apply]
  show ∑ j : Fin k, secondSide A Z' s' l j * c j
    = ∑ j : Fin k, (A *ᵥ (s' ᵥ* (c j • Z' ^ (j : ℕ)))) l
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.vecMul_smul, Matrix.mulVec_smul]
  show (A *ᵥ (s' ᵥ* Z' ^ (j : ℕ))) l * c j = c j * (A *ᵥ (s' ᵥ* Z' ^ (j : ℕ))) l
  exact mul_comm _ _

/-- Second seeds for which `A · O_k(Z', s')ᵀ` loses rank. -/
def BadSecond {F : Type*} [Field F] {n : ℕ} (k : ℕ) (A Z' : Matrix (Fin n) (Fin n) F)
    (s' : Fin n → F) : Prop :=
  ∃ c : Fin k → F, c ≠ 0 ∧ seedOp Z' c s' ∈ LinearMap.ker A.mulVecLin

/-- For a good second seed the matrix `A · O_k(Z', s')ᵀ` has rank `k`. -/
theorem rank_secondSide_transpose {F : Type*} [Field F] {n k : ℕ}
    (A Z' : Matrix (Fin n) (Fin n) F) (s' : Fin n → F) (hgood : ¬ BadSecond k A Z' s') :
    (secondSide A Z' s' : Matrix (Fin n) (Fin k) F)ᵀ.rank = k := by
  rw [Matrix.rank_transpose]
  have hli : LinearIndependent F (secondSide A Z' s' : Matrix (Fin n) (Fin k) F).col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    apply hgood
    refine ⟨c, fun h0 => hne (fun i => by rw [h0]; rfl), ?_⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← secondSide_mulVec]
    funext l
    have h1 := congrFun hc l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    show ∑ j : Fin k, secondSide A Z' s' l j * c j = 0
    exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans h1
  rw [← Matrix.finrank_span_range_col, finrank_span_eq_card hli, Fintype.card_fin]

/-- A sum of a constant over the points where a predicate holds. -/
theorem sum_ite_const_eq {S : Type*} [Fintype S] (P : S → Prop) [DecidablePred P] (a : ℕ) :
    ∑ x : S, (if P x then a else 0) = Nat.card {x : S // P x} * a := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_filter, Finset.sum_const,
    smul_eq_mul]

/-- **Two-sided bound (K12, no-small-factor case), operator form.** -/
theorem two_sided_bound {F : Type*} [Field F] [Finite F] {n k : ℕ}
    (Z Z' A : Matrix (Fin n) (Fin n) F)
    (hZ : ∀ c : Fin k → F, c ≠ 0 → IsUnit (∑ j : Fin k, c j • Z ^ (j : ℕ)))
    (hZ' : ∀ c : Fin k → F, c ≠ 0 → IsUnit (∑ j : Fin k, c j • Z' ^ (j : ℕ)))
    (hA : k ≤ A.rank) :
    (Nat.card F - 1) * Nat.card {p : (Fin n → F) × (Fin n → F) //
        (twoSided (k := k) Z A Z' p.1 p.2).det = 0}
      ≤ 2 * ((Nat.card F ^ k - 1) * Nat.card F ^ (n - k) * Nat.card F ^ n) := by
  classical
  cases nonempty_fintype F
  have hQ : 0 < Nat.card F := Nat.card_pos
  -- (i) few second seeds are bad
  have hbad : (Nat.card F - 1) * Nat.card {s' : Fin n → F // BadSecond k A Z' s'}
      ≤ (Nat.card F ^ k - 1) * Nat.card F ^ (n - k) := by
    have h1 : (Nat.card F - 1) * Nat.card {s' : Fin n → F // BadSecond k A Z' s'}
        ≤ (Nat.card F ^ Nat.card (Fin k) - 1) * Nat.card (LinearMap.ker A.mulVecLin) :=
      card_bad_le (seedOp Z') (seedOp_smul Z') (seedOp_bijective Z' hZ')
        (LinearMap.ker A.mulVecLin)
    rw [Nat.card_fin, card_ker_mulVecLin] at h1
    exact le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hQ (by omega)))
  -- (ii) the fibre over one second seed
  have hfib : ∀ s' : Fin n → F,
      (Nat.card F - 1) * Nat.card {s : Fin n → F // (twoSided (k := k) Z A Z' s s').det = 0}
        ≤ (if BadSecond k A Z' s' then (Nat.card F - 1) * Nat.card F ^ n else 0)
          + (Nat.card F ^ k - 1) * Nat.card F ^ (n - k) := by
    intro s'
    by_cases hb : BadSecond k A Z' s'
    · simp only [hb, ↓reduceIte]
      refine le_trans (Nat.mul_le_mul_left _ ?_) (Nat.le_add_right _ _)
      have h4 : Nat.card {s : Fin n → F // (twoSided (k := k) Z A Z' s s').det = 0}
          ≤ Nat.card (Fin n → F) := Nat.card_le_card_of_injective _ Subtype.val_injective
      rwa [Nat.card_fun, Nat.card_fin] at h4
    · simp only [hb, ↓reduceIte, zero_add]
      have h2 := one_sided_bound Z (secondSide A Z' s' : Matrix (Fin n) (Fin k) F) hZ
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
  have hconst : ∑ _s' : Fin n → F, (Nat.card F ^ k - 1) * Nat.card F ^ (n - k)
      = Nat.card F ^ n * ((Nat.card F ^ k - 1) * Nat.card F ^ (n - k)) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      Nat.card_fun, Nat.card_fin]
  rw [hsum, Finset.mul_sum]
  calc ∑ s' : Fin n → F, (Nat.card F - 1)
          * Nat.card {s : Fin n → F // (twoSided (k := k) Z A Z' s s').det = 0}
      ≤ ∑ s' : Fin n → F,
          ((if BadSecond k A Z' s' then (Nat.card F - 1) * Nat.card F ^ n else 0)
            + (Nat.card F ^ k - 1) * Nat.card F ^ (n - k)) :=
        Finset.sum_le_sum fun s' _ => hfib s'
    _ = Nat.card {s' : Fin n → F // BadSecond k A Z' s'} * ((Nat.card F - 1) * Nat.card F ^ n)
          + Nat.card F ^ n * ((Nat.card F ^ k - 1) * Nat.card F ^ (n - k)) := by
        rw [Finset.sum_add_distrib, sum_ite_const_eq, hconst]
    _ ≤ 2 * ((Nat.card F ^ k - 1) * Nat.card F ^ (n - k) * Nat.card F ^ n) := by
        have h5 := Nat.mul_le_mul_right (Nat.card F ^ n) hbad
        nlinarith [h5]

/-- **Two-sided bound (K12, no-small-factor case).** If `A` has rank at least `k` and every
irreducible factor of the characteristic polynomials of `Z` and `Z'` has degree at least `k`, the
minor of order `k` of `O(Z, s) · A · O(Z', s')ᵀ` vanishes for at most
`2 (q^k - 1) q^(n-k) q^n / (q - 1)` of the `q^(2n)` seed pairs. -/
theorem two_sided_bound_charpoly {F : Type*} [Field F] [Finite F] {n k : ℕ}
    (Z Z' A : Matrix (Fin n) (Fin n) F)
    (hfac : ∀ z : F[X], Irreducible z → z ∣ Z.charpoly → k ≤ z.natDegree)
    (hfac' : ∀ z : F[X], Irreducible z → z ∣ Z'.charpoly → k ≤ z.natDegree)
    (hA : k ≤ A.rank) :
    (Nat.card F - 1) * Nat.card {p : (Fin n → F) × (Fin n → F) //
        (twoSided (k := k) Z A Z' p.1 p.2).det = 0}
      ≤ 2 * ((Nat.card F ^ k - 1) * Nat.card F ^ (n - k) * Nat.card F ^ n) :=
  two_sided_bound Z Z' A
    (fun c hc => isUnit_sum_smul_pow Z Z.charpoly (Matrix.aeval_self_charpoly Z) hfac c hc)
    (fun c hc => isUnit_sum_smul_pow Z' Z'.charpoly (Matrix.aeval_self_charpoly Z') hfac' c hc)
    hA

end OrbitSketch
