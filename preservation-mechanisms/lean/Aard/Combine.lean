/-
AARD mechanisms, addendum: algebraic steps behind the combined results R41 to R43.
Produced using Claude to execute and run the generator architecture built by Kareem Ibrahem.

R41 (total failure needs `k ≥ q + 1`).  A nonzero form of degree `k ≤ q` over `F_q` has a nonzero value on `F_q^n`.
`exists_eval_ne_zero_of_totalDegree_lt` is the case `k < q`, for any polynomial; `homogeneous_eval_ne_zero` is the full
statement for forms of degree at most `q`.  `serre_affine` turns Serre's projective bound `k q^m + (1 + q + .. + q^(m-1))`
into the affine count `k q^(m+1) - (k - 1) q^m` of failing seeds (`m = n - 2`).

R42 (chain bases).  `transfer_choice` is the case split of the transfer step: the coefficient `c` of the last vector of
the long chain is either nonzero (keep the seed) or `c + 1` is nonzero (add the shifted seed), in every field.
`submodule_dim_bound` is the count `j e + Σ (d_i - e) = Σ d_i` behind the necessity of majorization, and
`flattest_le_iff` says that the flattest type has all parts at most `k` exactly when `d k ≥ n`.

R43 (reflection).  `orbit_transform_factor`: with the reflection identity `conj A_(n-j) = A_j q^(n-1-j) / A_(n-1)`, the
transform `q A_(k-1) conj A_(n-k-1) - A_k conj A_(n-k)` of R39 equals `q^(n-k-1) (A_(k-1) A_(k+1) - A_k^2) / A_(n-1)`.
`two_root_criterion`: for `n = 4`, `k = 2` the factor is `-(w₁² + w₁ w₂ + w₂²)` in the inverse roots of `1 + A_2 T + A_3 T²`.
-/
import Aard.Counting
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace Aard

open Finset

universe u

/-- A nonzero polynomial over a finite field whose total degree is below the size of the field has a nonzero value.
The variables and the field live in one universe, as in the library lemma used. -/
theorem exists_eval_ne_zero_of_totalDegree_lt {K σ : Type u} [Field K] [Fintype K] [Finite σ]
    (p : MvPolynomial σ K) (hp : p ≠ 0) (hdeg : p.totalDegree < Fintype.card K) :
    ∃ v : σ → K, MvPolynomial.eval v p ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hp
  apply MvPolynomial.eq_zero_of_eval_eq_zero σ K p hcon
  rw [MvPolynomial.mem_restrictDegree]
  intro s hs i
  have h1 : s i ≤ ∑ a ∈ s.support, s a := by
    by_cases hi : i ∈ s.support
    · exact Finset.single_le_sum (f := fun a => s a) (fun _ _ => Nat.zero_le _) hi
    · have h0 : s i = 0 := by simpa using hi
      omega
  have h2 : (s.sum fun _ e => e) ≤ p.totalDegree := MvPolynomial.le_totalDegree hs
  have h3 : (s.sum fun _ e => e) = ∑ a ∈ s.support, s a := rfl
  omega

/-- The entries of an exponent vector that vanishes away from `i` sum to its entry at `i`. -/
private theorem sum_support_eq {σ : Type*} (d : σ →₀ ℕ) (i : σ) (h : ∀ j, j ≠ i → d j = 0) :
    ∑ a ∈ d.support, d a = d i := by
  by_cases hi : i ∈ d.support
  · exact Finset.sum_eq_single_of_mem i hi (fun b _ hb => h b hb)
  · have h0 : d i = 0 := by simpa using hi
    rw [h0]
    refine Finset.sum_eq_zero (fun b hb => h b ?_)
    rintro rfl
    exact hi hb

/-- An exponent vector of degree `k` that vanishes away from `i` is `k` times the unit vector at `i`. -/
private theorem eq_single_of {σ : Type*} (d : σ →₀ ℕ) (i : σ) (k : ℕ) (hsum : ∑ a ∈ d.support, d a = k)
    (h : ∀ j, j ≠ i → d j = 0) : d = Finsupp.single i k := by
  classical
  have hi : d i = k := by rw [← sum_support_eq d i h]; exact hsum
  ext j
  by_cases hj : j = i
  · subst hj; simp [hi]
  · simp [h j hj, Ne.symm hj]

/-- A nonzero form of degree at most the size of the field has a nonzero value: the threshold of R41. -/
theorem homogeneous_eval_ne_zero {K σ : Type u} [Field K] [Fintype K] [Finite σ]
    (p : MvPolynomial σ K) (k : ℕ) (hhom : p.IsHomogeneous k) (hp : p ≠ 0) (hk : k ≤ Fintype.card K) :
    ∃ v : σ → K, MvPolynomial.eval v p ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have hdeg : ∀ d ∈ p.support, ∑ a ∈ d.support, d a = k := by
    intro d hd
    have h := hhom (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  apply hp
  apply MvPolynomial.eq_zero_of_eval_eq_zero σ K p hcon
  rw [MvPolynomial.mem_restrictDegree]
  intro s hs i
  by_contra hlt
  have hsum := hdeg s hs
  have hi : i ∈ s.support := by
    rw [Finsupp.mem_support_iff]; omega
  have hle : s i ≤ ∑ a ∈ s.support, s a :=
    Finset.single_le_sum (f := fun a => s a) (fun _ _ => Nat.zero_le _) hi
  have hk0 : k ≠ 0 := by omega
  have hother : ∀ j, j ≠ i → s j = 0 := by
    intro j hj
    by_contra hne
    have hjm : j ∈ s.support := Finsupp.mem_support_iff.mpr hne
    have hsub : ({i, j} : Finset σ) ⊆ s.support := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hi
      · rw [Finset.mem_singleton] at hx; subst hx; exact hjm
    have h2 := Finset.sum_le_sum_of_subset (f := fun a => s a) hsub
    rw [Finset.sum_pair (Ne.symm hj)] at h2
    have h3 : 0 < s j := Nat.pos_of_ne_zero hne
    omega
  have hs_eq : s = Finsupp.single i k := eq_single_of s i k hsum hother
  -- the value at the unit vector `e_i` is the coefficient of `X_i ^ k`
  have hev : MvPolynomial.eval (Pi.single i (1 : K)) p = p.coeff (Finsupp.single i k) := by
    rw [MvPolynomial.eval_eq, Finset.sum_eq_single (Finsupp.single i k)]
    · have hprod : (∏ x ∈ (Finsupp.single i k).support,
          ((Pi.single i (1 : K) : σ → K) x) ^ ((Finsupp.single i k : σ →₀ ℕ) x) : K) = 1 := by
        refine Finset.prod_eq_one (fun x hx => ?_)
        have hxi : x = i := by
          by_contra hne
          exact (Finsupp.mem_support_iff.mp hx) (by simp [Ne.symm hne])
        subst hxi
        simp
      rw [hprod, mul_one]
    · intro d hd hne
      have hex : ∃ j, j ≠ i ∧ d j ≠ 0 := by
        by_contra hno
        push Not at hno
        exact hne (eq_single_of d i k (hdeg d hd) hno)
      obtain ⟨j, hj, hdj⟩ := hex
      have hjm : j ∈ d.support := Finsupp.mem_support_iff.mpr hdj
      rw [Finset.prod_eq_zero hjm (by rw [Pi.single_eq_of_ne hj, zero_pow hdj]), mul_zero]
    · intro hnot
      rw [MvPolynomial.notMem_support_iff] at hnot
      rw [hnot, zero_mul]
  have hcoef : p.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  rw [hs_eq, ← hev] at hcoef
  exact hcoef (hcon _)

/-- Affine form of Serre's bound. -/
theorem serre_affine (q k : ℤ) (m : ℕ) :
    (q - 1) * (k * q ^ m + ∑ i ∈ range m, q ^ i) + 1 = k * q ^ (m + 1) - (k - 1) * q ^ m := by
  have h := mul_geom_sum q m
  rw [mul_add, h]
  ring

/-- The case split of the transfer step, valid in every field. -/
theorem transfer_choice {F : Type*} [Field F] (c : F) : c ≠ 0 ∨ c + 1 ≠ 0 := by
  by_cases h : c = 0
  · right
    simp [h]
  · left
    exact h

/-- The count behind the necessity of majorization. -/
theorem submodule_dim_bound (j e : ℕ) (d : ℕ → ℕ) (h : ∀ i < j, e ≤ d i) :
    j * e + ∑ i ∈ range j, (d i - e) = ∑ i ∈ range j, d i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, sum_range_succ]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h j (Nat.lt_succ_self j)
    have h3 : (j + 1) * e = j * e + e := by ring
    omega

/-- The flattest type of `n` in `d` parts has all parts at most `k` exactly when `d k ≥ n`. -/
theorem flattest_le_iff (n d k : ℕ) (hd : 0 < d) : (n + d - 1) / d ≤ k ↔ n ≤ d * k := by
  rw [Nat.div_le_iff_le_mul_add_pred hd]
  omega

/-- Factorization of the orbit transform of R39 through the reflection identity. -/
theorem orbit_transform_factor {K : Type*} [Field K] (q a b c d e an qk qk1 : K) (han : an ≠ 0)
    (hqk : qk = q * qk1) (hd : d = c * qk1 / an) (he : e = b * qk / an) :
    q * a * d - b * e = qk / an * (a * c - b ^ 2) := by
  subst hd he hqk
  field_simp

/-- `n = 4`, `k = 2`: with `A₁ = 1`, `A₂ = -(w₁ + w₂)` and `A₃ = w₁ w₂`. -/
theorem two_root_criterion {K : Type*} [Field K] (w1 w2 : K) :
    1 * (w1 * w2) - (-(w1 + w2)) ^ 2 = -(w1 ^ 2 + w1 * w2 + w2 ^ 2) := by
  ring

end Aard
