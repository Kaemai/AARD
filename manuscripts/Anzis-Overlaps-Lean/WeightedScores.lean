import Mathlib.Tactic.LinearCombination
import WeightedKernel
import WeightedDegrees

/-! The leading digit controls the cost of a right-kernel test.
We work with all nonzero vectors, avoiding a choice of projective representatives. -/

noncomputable section
open scoped Classical
open Finset Matrix
namespace Anzis.Weighted
variable {K : Type} [Field K] {k p y n h : ℕ}

def Z (p : ℕ) (f : Fin k → K) (i : ℕ) (x : Tape K n) : K :=
  ∑ j : Fin k, read p x (i+j.val) * f j

lemma Z_prev {f : Fin k → K} (ht : HasTop f h) (p : ℕ) (x : Tape K n)
    (a : K) {i l : ℕ} (hi : i < l) :
    Z p f i (x + bump (l+h) a) = Z p f i x := by
  apply sum_congr rfl
  intro j _
  by_cases hj : h < j.val
  · simp [ht.2 j hj]
  rw [read_bump_of_ne _ _ _ _ _ (by omega)]

lemma Z_current {f : Fin k → K} (j : Fin k) (hj : f j ≠ 0)
    (x : Tape K n) (a : K) {i : ℕ} (hi : p ≤ i + j.val) (hr : i + j.val < n) :
    Z p f i (x + bump (i+j.val) (a / f j)) = Z p f i x + a := by
  unfold Z
  rw [← sub_eq_iff_eq_add', ← sum_sub_distrib, sum_eq_single j]
  · rw [read_bump _ _ hi hr]
    field_simp
  · intro b _ hbj
    have hb : b.val ≠ j.val := fun h => hbj (Fin.ext h)
    rw [read_bump_of_ne _ _ _ _ _ (by omega), sub_self]
  · exact fun h => False.elim (h (mem_univ _))

lemma Z_blocked {f : Fin k → K} (ht : HasTop f h) (x : Tape K n)
    {i : ℕ} (hi : i + h + 1 = p) : Z p f i x ≠ 0 := by
  obtain ⟨⟨j, rfl, hj⟩, ht⟩ := ht
  unfold Z
  rw [sum_eq_single j]
  · simp [read, hi, hj]
  · intro b _ hbj
    have hb : b.val ≠ j.val := fun h => hbj (Fin.ext h)
    by_cases h : j.val < b.val
    · simp [ht b h]
    simp [read, show i+b.val+1 < p by omega]
  · exact fun h => False.elim (h (mem_univ _))


variable (S : Finset ℕ) [Fintype K]

def meanScore (k p y : ℕ) (f : Fin k → K) : ℚ :=
  avg (fun x : Inputs K k y => score (rows S k p x) (lastRow k p y x) f)

lemma high_zero {f : Fin k → K} (ht : HasTop f h)
    (hp : p ≤ y) (hhigh : ∀ i ∈ S, i+k ≤ y+h) :
    meanScore S k p y f = 0 := by
  obtain ⟨j, hj, hne⟩ := ht.1
  subst h
  let g := fun x : Inputs K k y =>
    bit (full (rows S k p x)) * bit (rows S k p x *ᵥ f = 0)
  have e := uniform_test (Z p f y) g (fun a => bump (y+j.val) (a / f j))
    (fun x a => Z_current j hne x a (by omega) (by omega)) (by
      intro x a
      have eq : rows S k p (x + bump (y+j.val) (a / f j)) = rows S k p x := by
        funext i b
        have hi := hhigh i i.property
        exact read_bump_of_ne _ _ _ _ _ (by omega)
      unfold g
      rw [eq])
  let m := fun x : Inputs K k y => g x * bit (Z p f y x = 0)
  have point (x : Inputs K k y) :
      score (rows S k p x) (lastRow k p y x) f = order K * m x - g x := by
    change g x * (order K * bit (Z p f y x = 0) - 1) = _
    unfold m
    ring
  have he := avg_congr _ _ point
  rw [avg_sub, avg_smul, show order K * avg m = avg g from e, sub_self] at he
  exact he

lemma blocked_zero {f : Fin k → K} (ht : HasTop f h) (y : ℕ)
    (hb : ¬ ∀ i ∈ S, i+h+1 ≠ p) : meanScore S k p y f = 0 := by
  push_neg at hb
  obtain ⟨i, hi, he⟩ := hb
  have point (x : Inputs K k y) : rows S k p x *ᵥ f ≠ 0 :=
    fun h₀ => Z_blocked ht x he (congrFun h₀ ⟨i,hi⟩)
  simp [meanScore, score, point, avg_const]

lemma low_bound {f : Fin k → K} (ht : HasTop f h) (hs : ∀ i ∈ S, i < y)
    (hfz : ∀ i ∈ S, i+h+1 ≠ p)
    (hp : p ≤ y) :
    (order K)^(S.card + 1) * meanScore S k p y f ≤
      (order K - 1) * (order K)^(S.filter fun i => i+h+1 < p).card := by
  let A := S.filter fun i => ¬ i+h+1 < p
  let L := S.filter fun i => i+h+1 < p
  let T := insert y A
  have htY : y ∉ A := fun hy => lt_irrefl _ (hs y (mem_filter.mp hy).1)
  have hcard : S.card + 1 = T.card + L.card := by
    dsimp [T]
    rw [card_insert_of_not_mem htY]
    have hcl : L.card + A.card = S.card :=
      filter_card_add_filter_neg_card_eq_card (fun i => i+h+1 < p)
    omega
  have testcost :
      avg (fun x : Inputs K k y => bit (∀ i ∈ T, Z p f i x = 0)) =
        (order K)⁻¹ ^ T.card := by
    obtain ⟨j, hj, hne⟩ := ht.1
    refine triangular T (Z p f) (fun i a => bump (i+h) (a / f j)) ?_ ?_
    · intro i hi x a
      have hi' : p ≤ i+h ∧ i ≤ y := by
        rcases mem_insert.mp hi with hiy | hiA
        · omega
        obtain ⟨his,hlo⟩ := mem_filter.mp hiA
        have hy := hs i his
        have hn := hfz i his
        omega
      rw [← hj]
      exact Z_current j hne x a (by omega) (by omega)
    · intro i _ l _ hlt x a
      exact Z_prev ht p x _ hlt
  let q := order K
  have hq : 1 < q := one_lt_order K
  have hpos : 0 < q := order_pos K
  have hstep : meanScore S k p y f ≤ (q-1) * (q⁻¹ ^ T.card) := by
    rw [← show avg (fun x : Inputs K k y => bit (∀ i ∈ T, Z p f i x = 0)) =
      q⁻¹ ^ T.card from testcost, ← avg_smul]
    apply avg_mono
    intro x
    have hnon := mul_nonneg (sub_nonneg.mpr hq.le)
      (bit_nonneg (∀ i ∈ T, Z p f i x = 0))
    by_cases hf : full (rows S k p x)
    · by_cases hR : rows S k p x *ᵥ f = 0
      · by_cases hY : lastRow k p y x ⬝ᵥ f = 0
        · have hit : ∀ i ∈ T, Z p f i x = 0 := by
            intro i hi
            rcases mem_insert.mp hi with rfl | hiA
            · exact hY
            · exact congrFun hR ⟨i,(mem_filter.mp hiA).1⟩
          rw [score, bit_true hf, bit_true hR, bit_true hY, bit_true hit]; simp [q]
        · simp only [score, bit_true hf, bit_true hR, bit_false hY, mul_zero, one_mul]
          exact le_trans (by norm_num) hnon
      · simpa [score, hR] using hnon
    · simpa [score, hf] using hnon
  have hz : q^T.card * (q⁻¹ ^ T.card) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hpos.ne', one_pow]
  change q^(S.card+1) * _ ≤ (q-1) * q^L.card
  refine (mul_le_mul_of_nonneg_left hstep (pow_nonneg hpos.le _)).trans ?_
  rw [hcard, pow_add]
  exact le_of_eq (by linear_combination (q-1) * q^L.card * hz)

end Anzis.Weighted
