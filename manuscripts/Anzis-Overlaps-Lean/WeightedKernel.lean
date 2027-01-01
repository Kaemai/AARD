import WeightedIdentity

/-! A pointwise relation between right-kernel tests and the loss at insertion. -/

noncomputable section
open scoped Classical
open Finset Matrix
namespace Anzis.Weighted
variable {K I : Type} [Field K] [Fintype K] [Fintype I] {k : ℕ}

omit [Fintype I] in
lemma right_count (A : Matrix I (Fin k) K) :
    (∑ f, bit (A *ᵥ f = 0)) = (order K)^(k-A.rank) := by
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin, ← Matrix.rank] at h
  have e : Module.finrank K (LinearMap.ker A.mulVecLin) = k - A.rank := by omega
  simpa only [Matrix.mulVecLin_apply, e, bit_true (zero_mem _), mul_one] using
    count_linear_fiber A.mulVecLin 0

lemma right_count_after (A : Matrix I (Fin k) K) (Y : Fin k → K)
    (hA : full A) :
    (∑ f, bit (A *ᵥ f = 0) * bit (Y ⬝ᵥ f = 0)) =
      (order K) ^ (k - Fintype.card I - 1) * bit (¬dep A Y) +
      (order K) ^ (k - Fintype.card I) * bit (dep A Y) := by
  by_cases hY : dep A Y
  · rw [bit_false (not_not.mpr hY), bit_true hY, mul_zero, zero_add, mul_one]
    obtain ⟨a, rfl⟩ := hY
    rw [← (full_rank A).mp hA, ← right_count A]
    apply sum_congr rfl
    intro f _
    by_cases he : A *ᵥ f = 0
    · have hz : A.vecMulLinear a ⬝ᵥ f = 0 := by
        rw [Matrix.vecMulLinear_apply, ← Matrix.dotProduct_mulVec, he, dotProduct_zero]
      rw [bit_true hz, mul_one]
    · rw [bit_false he, zero_mul]
  have hr := (full_rank _).mp ((full_after A Y).mpr ⟨hA,hY⟩)
  rw [Fintype.card_option] at hr
  rw [bit_true hY, bit_false hY, mul_zero, add_zero, mul_one, Nat.sub_sub,
    ← hr, ← right_count]
  apply sum_congr rfl
  intro f _
  rw [← bit_and]
  apply congrArg bit
  apply propext
  constructor
  · rintro ⟨h, hy⟩
    funext i
    cases i with
    | none => exact hy
    | some i => exact congrFun h i
  · intro h
    exact ⟨funext fun i => congrFun h (some i), congrFun h none⟩

def score (A : Matrix I (Fin k) K) (Y f : Fin k → K) : ℚ :=
  bit (full A) * bit (A *ᵥ f = 0) * (order K * bit (Y ⬝ᵥ f = 0) - 1)


lemma score_sum (A : Matrix I (Fin k) K) (Y : Fin k → K) (hm : Fintype.card I < k) :
    (∑ f ∈ univ.erase 0, score A Y f) =
    (order K - 1) * (((order K) ^ (k-Fintype.card I) - 1) * bit (full A) -
      (order K) ^ (k-Fintype.card I) * bit (full (after A Y))) := by
  rw [full_after]
  by_cases h : full A
  · have e : (∑ f, score A Y f) = order K * (∑ f, bit (A *ᵥ f = 0) * bit (Y ⬝ᵥ f = 0))
        - (∑ f, bit (A *ᵥ f = 0)) := by
      rw [mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro f _
      rw [score, bit_true h]
      ring
    rw [right_count_after _ _ h, right_count, (full_rank _).mp h] at e
    have s := sum_erase_add _ (score A Y) (mem_univ 0)
    rw [e] at s
    rw [eq_sub_iff_add_eq.mpr s]
    have z : score A Y 0 = order K - 1 := by simp [score,h]
    rw [z]
    have pe : (order K)^(k-Fintype.card I) =
        order K * (order K)^(k-Fintype.card I-1) := by
      conv_lhs => rw [show k-Fintype.card I = k-Fintype.card I-1+1 by omega, pow_succ']
    rw [pe]
    by_cases hd : dep A Y <;> simp [hd,h]; ring
  · simp [score, h]

end Anzis.Weighted
