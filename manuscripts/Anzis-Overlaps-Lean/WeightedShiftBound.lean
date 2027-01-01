import WeightedShift
import WeightedFree

/-! Theorem 6. The joint distribution need not be independent. We sum
the expected numbers of marked monic relations before taking the cutoff. -/

noncomputable section
open Finset Matrix
open scoped Classical
namespace Anzis.Weighted

variable {S : Finset ℕ} (K : Type) [Field K] [Fintype K] (k p y : ℕ)

def meanHits (i : ↥S) : ℚ :=
  avg (fun x : Inputs K k y => hits (rows S k p x) (lastRow k p y x) i)

lemma hits_lower (i : ↥S) (hp : p ≤ i.val) (hy : i.val < y) :
    w K k p y i ≤ meanHits K k p y i := by
  let T := partners y i
  let U := earlier p i
  let A := labels K i T
  let D := labels K i U \ A
  let g := fun f : ↥S → K => coupled (k:=k) p y f
  have hT : ∀ j ∈ T, j < i := fun j hj => (mem_filter.mp hj).2.1
  have hU : ∀ j ∈ U, j < i := fun j hj => (mem_filter.mp hj).2.1
  have ht : i ∉ T := fun h => lt_irrefl _ (hT i h)
  have hu : i ∉ U := fun h => lt_irrefl _ (hU i h)
  have dis : Disjoint A D := disjoint_left.mpr fun _ hf hd => (mem_sdiff.mp hd).2 hf
  have mono (f : ↥S → K) (hf : f ∈ A ∪ D) : monicAt i f := by
    rcases mem_union.mp hf with h | h
    · exact label_monic h hT
    · exact label_monic (mem_sdiff.mp h).1 hU
  have ba : ∑ _f ∈ A, (order K)⁻¹ ^ (k + min k (y-i.val)) ≤
      ∑ f ∈ A, avg (g f) := sum_le_sum fun _ hf => shifted_cost k hy hp hf
  have bd : ∑ _f ∈ D, (order K)⁻¹ ^ (2*k) ≤
      ∑ f ∈ D, avg (g f) :=
    sum_le_sum fun _ hf => free_cost k hy hp (mem_sdiff.mp hf).1
  rw [sum_const, nsmul_eq_mul, show (A.card : ℚ) = _ from labels_card K ht] at ba
  rw [sum_const, nsmul_eq_mul, show (D.card : ℚ) = _ from leftover_card K i T U hu] at bd
  refine le_trans (add_le_add ba bd) ?_
  rw [← sum_union dis, sum_avg]
  apply avg_mono
  intro x
  exact dominated (rows S k p x) (lastRow k p y x) i _ mono

def cutoff (u : ↥S) : ℚ :=
  order K * w K k p y u + (order K - 1) * ∑ i ∈ later u, w K k p y i

/-- Every eligible cutoff gives a lower bound, simultaneously. -/
theorem shifted_cutoff (hs : ∀ j ∈ S, j < y) (u : ↥S) (hu : p ≤ u.val) :
    cutoff K k p y u ≤ J K S k p y := by
  have avgStep := avg_mono _ _ (fun x : Inputs K k y =>
    point_cutoff (rows S k p x) (lastRow k p y x) u)
  rw [avg_add, avg_smul, avg_smul] at avgStep
  have high : ∑ i ∈ later u, w K k p y i ≤ ∑ i ∈ later u, meanHits K k p y i := by
    apply sum_le_sum
    intro i hi
    exact hits_lower K k p y i (hu.trans (mem_filter.mp hi).2.le) (hs i i.property)
  have lo := hits_lower K k p y u hu (hs _ u.property)
  have h := add_le_add (mul_le_mul_of_nonneg_left lo (order_pos K).le)
    (mul_le_mul_of_nonneg_left high (sub_nonneg.mpr (one_lt_order K).le))
  unfold meanHits at h
  rw [sum_avg] at h
  exact h.trans avgStep

/-- The exact maximum in (1) of Theorem 6. -/
theorem theorem6 (hs : ∀ j ∈ S, j < y)
    (ne : (univ.filter fun i : ↥S => p ≤ i.val).Nonempty) :
    (univ.filter fun i : ↥S => p ≤ i.val).sup' ne (cutoff K k p y) ≤ J K S k p y := by
  apply Finset.sup'_le
  intro u hu
  exact shifted_cutoff K k p y hs u (mem_filter.mp hu).2

end Anzis.Weighted
