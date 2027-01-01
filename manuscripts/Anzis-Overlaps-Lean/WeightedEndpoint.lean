import WeightedScores

/-! Summing the scores. The finite geometric sum keeps the last subtraction,
giving an endpoint estimate stronger than the coarsened uniform bound. -/

noncomputable section
open Finset Matrix
namespace Anzis.Weighted

def allowed (S : Finset ℕ) (u p : ℕ) :=
  (Finset.range u).filter (fun h => ∀ i ∈ S, i+h+1 ≠ p)

lemma mem_allowed {S : Finset ℕ} {u p h : ℕ} :
    h ∈ allowed S u p ↔ h < u ∧ ∀ i ∈ S, i+h+1 ≠ p := by
  rw [allowed, mem_filter, mem_range]

open scoped Classical

variable {K : Type} [Field K] [Fintype K] {k : ℕ}

lemma restrict_degrees (D : Finset ℕ) (G : (Fin k → K) → ℚ)
    (hz : ∀ f h, HasTop f h → h ∉ D → G f = 0) :
    ∑ f ∈ univ.erase 0, G f = ∑ h ∈ D, ∑ f ∈ univ.filter (fun f => HasTop f h), G f := by
  have nz (f : Fin k → K) (h : ℕ) (ht : HasTop f h) : f ≠ 0 := by
    obtain ⟨i, _, hi⟩ := ht.1
    exact fun e => hi (congrFun e i)
  simp_rw [sum_filter]
  rw [sum_comm]
  have zeroTerm : (∑ h ∈ D, if HasTop (0 : Fin k → K) h then G 0 else 0) = 0 := by
    exact sum_eq_zero fun h _ => if_neg (fun ht => nz _ _ ht rfl)
  rw [← sum_erase_add _ _ (mem_univ (0 : Fin k → K)), zeroTerm, add_zero]
  apply sum_congr rfl
  intro f hf
  obtain ⟨h, htop, hu⟩ := existsUnique_hasTop f (mem_erase.mp hf).1
  rw [sum_eq_single h]
  · exact (if_pos htop).symm
  · exact fun b _ hb => if_neg fun ht => hb (hu b ht)
  · intro hn
    rw [if_pos htop]
    exact hz f h htop hn

variable (K : Type) [Field K] [Fintype K] (S : Finset ℕ) (k p y : ℕ)

lemma degree_total (δ : ℕ) (hd : 0 < δ) (hg : ∀ i ∈ S, i+δ ≤ y) (hp : p ≤ y) :
    (order K)^(S.card+1) *
      (∑ f ∈ univ.erase (0 : Fin k → K), meanScore S k p y f) ≤
        (order K - 1) * ((order K)^(max (k-δ) p) - 1) := by
  let q := order K
  have hq : 1 < q := one_lt_order K
  have hpos : 0 < q := order_pos K
  have hs : ∀ i ∈ S, i < y := by
    intro i hi
    have := hg i hi
    omega
  let D := allowed S (k-δ) p
  let L := fun h : ℕ => S.filter fun i => i+h+1 < p
  let G := fun f : Fin k → K => meanScore S k p y f
  have hz (f : Fin k → K) (h : ℕ) (ht : HasTop f h) (he : h ∉ D) : G f = 0 := by
    by_cases ha : ∀ i ∈ S, i+h+1 ≠ p
    · have hlo : ¬ h < k-δ := fun h₀ => he (mem_allowed.mpr ⟨h₀,ha⟩)
      apply high_zero S ht hp
      intro i hi
      have := hg i hi
      omega
    exact blocked_zero S ht y ha
  rw [restrict_degrees D G hz, mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (degree_sum_strong S (k-δ) p q hq)
    (sub_nonneg.mpr hq.le))
  rw [mul_sum]
  apply sum_le_sum
  intro h hh
  let A := univ.filter fun f : Fin k → K => HasTop f h
  let c := (q-1) * q^(L h).card
  have hc : 0 ≤ c := mul_nonneg (sub_nonneg.mpr hq.le) (pow_nonneg hpos.le _)
  rw [mul_sum]
  calc
    _ ≤ ∑ _f ∈ A, c := by
      apply sum_le_sum
      intro f hf
      exact low_bound S (mem_filter.mp hf).2 hs (mem_allowed.mp hh).2 hp
    _ = (A.card : ℚ) * c := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (q-1) * q^h * c := mul_le_mul_of_nonneg_right (degree_card K k h) hc
    _ = _ := by
      change _ = (q-1) * ((q-1) * q^(h+(L h).card))
      rw [pow_add]
      dsimp [c]
      ring


lemma mean_identity (hm : S.card < k) :
    (∑ f ∈ univ.erase (0 : Fin k → K), meanScore S k p y f) =
     (order K - 1) * (((order K) ^ (k-S.card) - 1) * P K S k p y -
      (order K) ^ (k-S.card) * Q K S k p y) := by
  let H := fun (f : Fin k → K) (x : Inputs K k y) =>
    score (rows S k p x) (lastRow k p y x) f
  have e := sum_avg (univ.erase (0 : Fin k → K)) H
  have hm' : Fintype.card (↥S) < k := by simpa using hm
  have point (x : Inputs K k y) := score_sum (rows S k p x) (lastRow k p y x) hm'
  have r := avg_congr _ _ point
  rw [Fintype.card_coe, avg_smul, avg_sub, avg_smul, avg_smul] at r
  exact e.trans r

/-- The finite geometric sum gives a small strict improvement over the
uniform bound. -/
theorem insertion_loss (δ : ℕ) (hd : 0 < δ) (hg : ∀ i ∈ S, i+δ ≤ y)
    (hp : p ≤ y) (hm : S.card < k) (hpw : p ≤ k) :
    (1 - (order K)⁻¹ ^ (k - S.card)) * P K S k p y - Q K S k p y ≤
      (order K)⁻¹ ^ (1 + min (k-p) δ) - (order K)⁻¹ ^ (k+1) := by
  have h := degree_total K S k p y δ hd hg hp
  rw [mean_identity K S k p y hm, mul_left_comm] at h
  let q := order K
  let m := S.card
  let e := k-m
  let d := 1 + min (k-p) δ
  let a := max (k-δ) p
  have hq : 0 < q := order_pos K
  have pos := sub_pos.mpr (one_lt_order K)
  have r := le_of_mul_le_mul_left h pos
  have ha : d+a = k+1 := by dsimp [a,d]; omega
  have he : m+1+e = k+1 := by dsimp [m,e]; omega
  have mulE : q^(k+1) * q⁻¹ ^ e = q^(m+1) := by
    rw [← he, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hq.ne', one_pow, mul_one]
  have mulD : q^(k+1) * q⁻¹ ^ d = q^a := by
    rw [← ha, add_comm d, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hq.ne', one_pow, mul_one]
  have self : q^(k+1) * q⁻¹ ^ (k+1) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hq.ne', one_pow]
  have mulQ : q^(m+1) * q^e = q^(k+1) := by rw [← pow_add, he]
  let X := P K S k p y
  let Y := Q K S k p y
  change q^(m+1) * ((q^e-1)*X-q^e*Y) ≤ q^a - 1 at r
  change (1-q⁻¹ ^ e)*X-Y ≤ q⁻¹ ^ d - q⁻¹ ^ (k+1)
  apply le_of_mul_le_mul_left _ (pow_pos hq (k+1))
  linear_combination r - X * mulE - mulD + self + (Y-X) * mulQ

