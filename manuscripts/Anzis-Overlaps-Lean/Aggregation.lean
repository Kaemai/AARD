import Completion
import WeightedShiftBound

/-!
# Summing the signed changes over successive prefixes

For any start set, subtract the independent benchmark only after
multiplying the prefix probability by its completion factor. This gives
an exact identity, with a correction from each insertion. The final
sufficient inequality uses a lower bound from any available cutoff.
-/

open Finset
noncomputable section
namespace Anzis.Weighted

/-- Earlier starts at the time y is inserted. -/
def before (S : Finset ℕ) (y : ℕ) := S.filter fun i => i < y

/-- Signed change before multiplying by the remaining factors. -/
def gain (K : Type) [Field K] [Fintype K] (T : Finset ℕ) (k p y : ℕ) : ℚ :=
  if y < p then (order K)⁻¹ ^ (k-T.card)
  else J K T k p y - (order K)⁻¹ ^ (k-T.card) * (1 - P K T k p y)

/-- Completed probability for a rectangular prefix. -/
def potential (K : Type) [Field K] [Fintype K] (S : Finset ℕ) (k p n : ℕ) : ℚ :=
  success K S k p n * B K (k-S.card)

variable (K : Type) [Field K] [Fintype K] (S : Finset ℕ) (k p n : ℕ)

theorem potential_step (y : ℕ) (hS : ∀ i ∈ S, i < y) (hm : S.card < k)
    (hp : p ≤ k) (hn : y+k ≤ n) :
    potential K (insert y S) k p n = potential K S k p n +
      B K (k-(S.card+1)) * gain K S k p y := by
  have hy : y ∉ S := fun h => lt_irrefl _ (hS y h)
  have step : B K (k-S.card) = B K (k-(S.card+1)) * (1 - (order K)⁻¹^(k-S.card)) := by
    rw [show k-S.card = k-(S.card+1)+1 by omega]
    exact prod_range_succ _ _
  unfold potential gain
  rw [card_insert_of_not_mem hy,step]
  split
  · rename_i h
    have low (i : ℕ) (hi : i ∈ S) : i < p := lt_trans (hS i hi) h
    have every : ∀ i ∈ insert y S, i < p := (forall_mem_insert _ _ _).mpr ⟨h,low⟩
    simp only [success,prescribed_full hp every,prescribed_full hp low,bit_true,avg_const]
    ring
  · rename_i h
    have hlo : ∀ i ∈ S, i+k ≤ y+k := fun i hi => Nat.add_le_add_right (hS i hi).le k
    have hhi : ∀ i ∈ insert y S, i+k ≤ y+k :=
      (forall_mem_insert _ _ _).mpr ⟨le_rfl,hlo⟩
    have eq : success K (insert y S) k p (y+k) = Q K S k p y := by
      unfold success Q
      exact avg_congr _ _ fun x => by rw [full_insert S hy]
    rw [success_shorten K S k p (y+k) n hn hlo,
      success_shorten K _ k p (y+k) n hn hhi,eq,weighted_identity _ _ _ _ _ hS (by omega) hm.le]
    change _ = P K S k p y * _ + _
    ring

theorem aggregate (hm : S.card ≤ k) (hp : p ≤ k) (hn : ∀ i ∈ S, i+k ≤ n) :
    potential K S k p n - B K k =
      ∑ y ∈ S, B K (k-((before S y).card+1)) * gain K (before S y) k p y := by
  induction S using Finset.induction_on_max with
  | h0 => simp [potential, empty_success]
  | step y T hlt ih =>
    have ny : y ∉ T := fun h => lt_irrefl y (hlt y h)
    rw [card_insert_of_not_mem ny] at hm
    have last : before (insert y T) y = T := by
      rw [before, filter_insert, if_neg (lt_irrefl y), filter_eq_self.mpr hlt]
    have earlier (j : ℕ) (hj : j ∈ T) : before (insert y T) j = before T j := by
      rw [before, filter_insert, if_neg (not_lt_of_ge (hlt j hj).le), before]
    rw [potential_step _ _ _ _ _ _ hlt hm hp (hn y (mem_insert_self ..)),
      sum_insert ny,last]
    have old := ih (by omega) (fun i hi => hn i (mem_insert_of_mem hi))
    rw [add_comm, add_sub_assoc, old]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [earlier i hi]

/-- The exact aggregate criterion allows positive and negative insertions
to compensate. There is no sign condition on individual summands. -/
theorem square_iff_sum (hm : S.card = k) (hp : p < k) (hn : ∀ i ∈ S, i+k ≤ n) :
    B K k ≤ success K S k p n ↔
      0 ≤ ∑ y ∈ S, B K (k-((before S y).card+1)) * gain K (before S y) k p y := by
  rw [← aggregate K S k p n hm.le hp.le hn, sub_nonneg]
  have h : B K (k-S.card) = 1 := by simp [hm,B]
  rw [potential,h,mul_one]


/-- Best of the zero bound and the shifted cutoff bounds. -/
def shiftedFloor (y : ℕ) : ℚ :=
  let A := univ.filter fun i : ↥S => p ≤ i.val
  if h : A.Nonempty then max 0 (A.sup' h (cutoff K k p y)) else 0

theorem shiftedFloor_le (y : ℕ) (hs : ∀ i ∈ S, i < y) :
    shiftedFloor K S k p y ≤ J K S k p y := by
  unfold shiftedFloor
  dsimp only
  split
  · rename_i h
    exact max_le (J_nonneg S k p y K) (theorem6 K k p y hs h)
  · exact J_nonneg S k p y K

/-- Lower estimate on a signed insertion, with a chosen minimum gap. -/
def lowerGain (y δ : ℕ) : ℚ :=
  let t := (order K)⁻¹
  if y < p then t ^ (k-S.card)
  else max (t^(k+1) - t^(1+min (k-p) δ))
    (shiftedFloor K S k p y - t^(k-S.card) * (1 - P K S k p y))

theorem lowerGain_le (y δ : ℕ) (hδ : 0 < δ) (hg : ∀ i ∈ S, i+δ ≤ y)
    (hm : S.card < k) (hp : p ≤ k) :
    lowerGain K S k p y δ ≤ gain K S k p y := by
  unfold lowerGain gain
  dsimp only
  split
  · exact le_rfl
  · rename_i h
    have hs : ∀ i ∈ S, i < y := fun i hi => by have := hg i hi; omega
    apply max_le
    · have hx := (le_max_right _ _).trans (endpoint K S k p y δ hδ hg (by omega) hm hp)
      linarith
    · exact sub_le_sub (shiftedFloor_le K S k p y hs) le_rfl

/-- A sufficient aggregate test using both estimates together. -/
theorem combined_sufficient (hm : S.card = k) (hp : p < k) (hn : ∀ i ∈ S, i+k ≤ n)
    (δ : ℕ → ℕ) (hd : ∀ y ∈ S, 0 < δ y)
    (hg : ∀ y ∈ S, ∀ i ∈ before S y, i+δ y ≤ y)
    (h : 0 ≤ ∑ y ∈ S, B K (k-((before S y).card+1)) *
      lowerGain K (before S y) k p y (δ y)) :
    B K k ≤ success K S k p n := by
  apply (square_iff_sum K S k p n hm hp hn).mpr
  refine h.trans (sum_le_sum ?_)
  intro y hy
  have hsub : before S y ⊂ S := by
    refine ⟨filter_subset _ _,fun hs => ?_⟩
    exact lt_irrefl _ (mem_filter.mp (hs hy)).2
  have ht : (before S y).card < k := (card_lt_card hsub).trans_eq hm
  have pos : 0 ≤ B K (k-((before S y).card+1)) := by
    rw [benchmark_eq]
    exact (Joint.B_pos _ (one_lt_order K) _).le
  exact mul_le_mul_of_nonneg_left (lowerGain_le K _ k p y _ (hd y hy) (hg y hy) ht hp.le) pos

end Anzis.Weighted
