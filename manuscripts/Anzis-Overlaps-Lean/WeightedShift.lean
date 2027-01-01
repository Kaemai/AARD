import WeightedLabels

/-! Each polynomial supported on earlier starts with partners contributes
a pair of shifted relations at the cost of the union of their intervals. -/

noncomputable section
open Finset Matrix
open scoped Classical
namespace Anzis.Weighted

variable {K : Type} [Field K] {S : Finset ℕ} {k p y n : ℕ} {i : ↥S} {f : ↥S → K}

def output (p : ℕ) (f : ↥S → K) (l : ℕ) (x : Tape K n) : K :=
  ∑ j : ↥S, f j * read p x (j.val+l)

lemma fresh_output (hf : monicAt i f) (x : Tape K n) (b : K)
    {l : ℕ} (hp : p ≤ i.val) (hl : i.val+l < n) :
    output p f l (x + bump (i.val+l) b) = output p f l x + b := by
  unfold output
  rw [← sub_eq_iff_eq_add', ← sum_sub_distrib, sum_eq_single i]
  · rw [read_bump _ _ (by omega) hl, hf.1, one_mul, one_mul, add_sub_cancel_left]
  · intro j _ hji
    have h : j.val ≠ i.val := fun he => hji (Subtype.ext he)
    rw [read_bump_of_ne _ _ _ _ _ (by omega), sub_self]
  exact fun h => False.elim (h (mem_univ _))

lemma previous_output (hf : monicAt i f) (x : Tape K n) (b : K)
    {l r : ℕ} (hr : r < l) :
    output p f r (x + bump (i.val+l) b) = output p f r x := by
  apply sum_congr rfl
  intro j _
  by_cases h : i.val < j.val
  · rw [hf.2 j h, zero_mul, zero_mul]
  rw [read_bump_of_ne _ _ _ _ _ (by omega)]


lemma shifted_dep [Fintype K] (hiy : i.val < y)
    (hf : f ∈ labels K i (partners y i)) (x : Inputs K k y)
    (hs : ∀ l ∈ Ico (y-i.val) (y-i.val+k), output p f l x = 0) :
    dep (rows S k p x) (lastRow k p y x) := by
  let d := y-i.val
  let v := fun a : ↥S => fun j : Fin k => read p x (a.val+d+j.val)
  let A := rows S k p x
  let Y := lastRow k p y x
  let M := Submodule.span K (Set.range A.row)
  have hg : (∑ a, f a • v a) = 0 := by
    funext j
    have eq := hs (d+j.val) (mem_Ico.mpr (by dsimp [d]; omega))
    simp only [Finset.sum_apply, v, Pi.smul_apply, smul_eq_mul, add_assoc]
    exact eq
  have rem : (∑ a ∈ univ.erase i, f a • v a) = -Y := by
    rw [← sum_erase_add _ _ (mem_univ i), (mem_labels.mp hf).1, one_smul] at hg
    have v0 : v i = Y := by
      funext j
      dsimp [v,Y,lastRow,d]
      rw [Nat.add_sub_of_le hiy.le]
    rw [v0, add_eq_zero_iff_eq_neg] at hg
    exact hg
  have hm : -Y ∈ M := by
    rw [← rem]
    apply Submodule.sum_mem
    intro j hj
    by_cases ha : j ∈ partners y i
    · have hs' : j.val+d ∈ S := (mem_filter.mp ha).2.2
      exact Submodule.smul_mem M _ (Submodule.subset_span
        (show v j ∈ Set.range A.row from ⟨⟨j.val+d, hs'⟩,rfl⟩))
    rw [(mem_labels.mp hf).2 j (mem_erase.mp hj).1 ha, zero_smul]
    exact zero_mem _
  rw [dep, range_vecMulLinear]
  exact (Submodule.neg_mem_iff M).mp hm

variable [Fintype K]
lemma shifted_cost (k : ℕ) (hiy : i.val < y) (hp : p ≤ i.val)
    (hf : f ∈ labels K i (partners y i)) :
    (order K)⁻¹ ^ (k + min k (y-i.val)) ≤ avg (coupled (k:=k) p y f) := by
  let d := y-i.val
  let T := Ico 0 k ∪ Ico d (d+k)
  have hc : T.card ≤ k + min k (y-i.val) := by
    have h1 : T.card ≤ (Ico 0 k).card + (Ico d (d+k)).card := card_union_le _ _
    have hs : T ⊆ Ico 0 (d+k) := by
      intro j hj
      rcases mem_union.mp hj with h | h <;> rw [mem_Ico] at h ⊢ <;> omega
    have h2 := card_le_card hs
    simp only [Nat.card_Ico] at h1 h2
    dsimp [d] at h1 h2
    omega
  have ht := label_monic hf (fun _ h => (mem_filter.mp h).2.1)
  have e := triangular T (output (n:=y+k) p f) (fun j a => bump (i.val+j) a) (by
      intro l hl x b
      apply fresh_output ht x b hp
      rcases mem_union.mp hl with h | h <;> rw [mem_Ico] at h <;> (try dsimp [d] at h) <;> omega)
    (fun _ _ _ _ hlt x b => previous_output ht x b hlt)
  refine le_trans (pow_le_pow_of_le_one (inv_nonneg.mpr (order_pos K).le)
    (inv_le_one_of_one_le₀ (one_lt_order K).le) hc) ?_
  rw [← e]
  apply avg_mono
  intro x
  by_cases h : ∀ l ∈ T, output p f l x = 0
  · have hr : (rows S k p x).vecMulLinear f = 0 := by
      funext j
      exact h j.val (mem_union_left _ (mem_Ico.mpr ⟨Nat.zero_le _, j.isLt⟩))
    have hd := shifted_dep (p:=p) hiy hf x (fun j hj => h j (mem_union_right _ hj))
    rw [bit_true h, coupled, bit_true (And.intro hr hd)]
  rw [bit_false h]
  exact bit_nonneg _

end Anzis.Weighted
