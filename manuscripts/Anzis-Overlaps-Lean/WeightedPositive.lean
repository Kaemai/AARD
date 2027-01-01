import WeightedMain

/-! The support of the positive correction. A pair of zero windows gives a
quantitative lower bound without requiring a uniform law for all marked pairs. -/

noncomputable section
open Finset Matrix
namespace Anzis.Weighted

lemma prescribed_full {K : Type} [Field K] {S : Finset ℕ} {k p n : ℕ}
    (hp : p ≤ k) (hs : ∀ i ∈ S, i < p) (x : Tape K n) :
    full (rows S k p x) := by
  rw [full, ← Matrix.vecMul_injective_iff, ← Matrix.coe_vecMulLinear,
      injective_iff_map_eq_zero]
  intro a ha
  by_contra hn
  classical
  let A := univ.filter fun i : ↥S => a i ≠ 0
  have he : A.Nonempty := by
    by_contra h
    apply hn
    funext i
    by_contra hi
    exact h ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let j := A.max' he
  have hj := hs j j.property
  let l : Fin k := ⟨p - (j.val + 1), by omega⟩
  have hl : j.val + l.val + 1 = p := by dsimp [l]; omega
  have z : (∑ i : ↥S, a i * read p x (i.val+l.val)) = 0 := congrFun ha l
  rw [sum_eq_single j] at z
  · have hj' : a j ≠ 0 := (mem_filter.mp (A.max'_mem he)).2
    exact hj' (by simpa [read,hl] using z)
  · intro b _ hbj
    by_cases hb : a b = 0
    · simp [hb]
    have hbj' : b.val < j.val := lt_of_le_of_ne
      (A.le_max' b (mem_filter.mpr ⟨mem_univ _, hb⟩)) (fun h => hbj (Subtype.ext h))
    simp [read, show b.val+l.val+1 < p by omega]
  · exact fun h => False.elim (h (mem_univ _))

variable (K : Type) [Field K] [Fintype K] (S : Finset ℕ) (k p y : ℕ)

/-- The monomial contribution at each free old start. -/
theorem zero_pair (i : ℕ) (hi : i ∈ S) (hpi : p ≤ i) (hiy : i < y) :
    order K * (order K)⁻¹ ^ (k + min k (y-i)) ≤ J K S k p y := by
  let T := Ico i (i+k) ∪ Ico y (y+k)
  have hc : T.card ≤ k + min k (y-i) := by
    have h1 : T.card ≤ (Ico i (i+k)).card + (Ico y (y+k)).card := card_union_le _ _
    have hs : T ⊆ Ico i (y+k) := by
      intro j hj
      rcases mem_union.mp hj with h | h <;> rw [mem_Ico] at h ⊢ <;> omega
    have h2 := card_le_card hs
    simp only [Nat.card_Ico] at h1 h2
    omega
  have he := triangular T (fun j (x : Inputs K k y) => read p x j)
      (fun j a => bump j a) (by
        intro j hj x a
        rcases mem_union.mp hj with h | h <;> rw [mem_Ico] at h <;>
          exact read_bump x a (by omega) (by omega))
      (fun _ _ _ _ hlt x a => read_bump_of_ne _ _ _ x a hlt.ne)
  have hq := order_pos K
  have ho := (one_lt_order K).le
  refine le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (inv_nonneg.mpr hq.le) (inv_le_one_of_one_le₀ ho) hc) hq.le) ?_
  rw [← he, ← avg_smul]
  apply avg_mono
  intro x
  let C := rows S k p x
  let Y := lastRow k p y x
  by_cases h : ∀ j ∈ T, read p x j = 0
  · have hY : Y = 0 := by
      funext b
      exact h (y+b.val) (mem_union_right _ (mem_Ico.mpr (by omega)))
    have hC : C.row ⟨i,hi⟩ = 0 := by
      funext b
      exact h (i+b.val) (mem_union_left _ (mem_Ico.mpr (by omega)))
    have hd : dep C Y := by unfold dep; rw [hY]; exact zero_mem _
    have hf : ¬full C := fun hl => LinearIndependent.ne_zero ⟨i,hi⟩ hl hC
    have hh := mt (full_rank C).mpr hf
    have hb := C.rank_le_card_height
    have hle : 1 ≤ Fintype.card (↥S) - C.rank := by omega
    rw [bit_true h, mul_one]
    change _ ≤ weight C Y
    rw [weight, bit_true (And.intro hf hd), mul_one]
    simpa using pow_le_pow_right₀ ho hle
  · rw [bit_false h, mul_zero]
    exact mul_nonneg (pow_nonneg hq.le _) (bit_nonneg _)

/-- The positivity assertion in Theorem 6. -/
theorem positive_iff (hp : p ≤ k) (hs : ∀ i ∈ S, i < y) :
    0 < J K S k p y ↔ ∃ i ∈ S, p ≤ i := by
  constructor
  · intro h
    by_contra hn
    push_neg at hn
    have he (x : Inputs K k y) : weight (rows S k p x) (lastRow k p y x) = 0 := by
      simp [weight, prescribed_full hp hn x]
    have hz : J K S k p y = 0 := (avg_congr _ _ he).trans (avg_const 0)
    exact (ne_of_gt h) hz
  · rintro ⟨i, hi, hpi⟩
    exact lt_of_lt_of_le (mul_pos (order_pos K) (pow_pos (inv_pos.mpr (order_pos K)) _))
      (zero_pair K S k p y i hi hpi (hs i hi))

end Anzis.Weighted
