import WeightedBase

/-! The rectangular weighted identity and the corresponding square criterion. -/

noncomputable section
open scoped Classical
open Finset Matrix
namespace Anzis.Weighted

variable {K I : Type} [Field K] [Fintype I] {k : ℕ}
def full (A : Matrix I (Fin k) K) : Prop := LinearIndependent K A.row
def dep (A : Matrix I (Fin k) K) (Y : Fin k → K) : Prop :=
  Y ∈ LinearMap.range A.vecMulLinear

def after (A : Matrix I (Fin k) K) (Y : Fin k → K) : Matrix (Option I) (Fin k) K
  | none => Y
  | some i => A i

lemma full_after (A : Matrix I (Fin k) K) (Y : Fin k → K) :
    full (after A Y) ↔ full A ∧ ¬dep A Y := by
  unfold full dep
  rw [linearIndependent_option, range_vecMulLinear]
  rfl

lemma full_rank (A : Matrix I (Fin k) K) :
    full A ↔ A.rank = Fintype.card I := by
  rw [Matrix.rank_eq_finrank_span_row, eq_comm]
  exact linearIndependent_iff_card_eq_finrank_span

variable [Fintype K]
/-- Weight appearing in the deficient-history contribution. -/
def weight (A : Matrix I (Fin k) K) (Y : Fin k → K) : ℚ :=
  order K ^ (Fintype.card I - A.rank) * bit (¬full A ∧ dep A Y)

lemma count_linear_fiber {V W : Type} [AddCommGroup V] [Module K V] [Fintype V]
    [AddCommGroup W] [Module K W] (L : V →ₗ[K] W) (w : W) :
    (∑ v, bit (L v = w)) =
    order K ^ Module.finrank K (LinearMap.ker L) * bit (w ∈ LinearMap.range L) := by
  by_cases hw : w ∈ LinearMap.range L
  · rw [bit_true hw, mul_one]
    obtain ⟨u, rfl⟩ := hw
    rw [← Equiv.sum_comp (Equiv.addRight u) (fun v => bit (L v = L u))]
    simp only [Equiv.coe_addRight, map_add, add_eq_right]
    have h : Fintype.card (LinearMap.ker L) =
        Fintype.card K ^ Module.finrank K (LinearMap.ker L) := Module.card_eq_pow_finrank
    simp only [order, ← Nat.cast_pow, ← h]
    change (∑ v, bit (L v = 0)) =
      (Fintype.card {v : V // v ∈ LinearMap.ker L} : ℚ)
    simp [bit, Fintype.card_subtype, LinearMap.mem_ker]
  · rw [bit_false hw, mul_zero]
    exact sum_eq_zero (fun v _ => bit_false fun hv => hw ⟨v,hv⟩)

lemma count_representations [DecidableEq I] (A : Matrix I (Fin k) K) (Y : Fin k → K) :
    (∑ a, bit (A.vecMulLinear a = Y)) =
      bit (full A) - bit (full (after A Y)) + weight A Y := by
  have e : Module.finrank K (LinearMap.ker A.vecMulLinear) = Fintype.card I - A.rank := by
    have h := A.vecMulLinear.finrank_range_add_finrank_ker
    rw [Module.finrank_pi, ← Matrix.mulVecLin_transpose, ← Matrix.rank,
      Matrix.rank_transpose, Matrix.mulVecLin_transpose] at h
    omega
  rw [count_linear_fiber, e]
  unfold weight
  rw [full_after]
  change _ * bit (dep A Y) = _
  by_cases h : full A
  · have hr := (full_rank A).mp h
    by_cases hY : dep A Y <;> simp [h,hr,hY]
  · simp [h]

variable (S : Finset ℕ) (k p y : ℕ)

/-- The prescribed tape with its final window included. -/
abbrev Inputs (K : Type) (k y : ℕ) := Tape K (y+k)

def P (K : Type) [Field K] [Fintype K] (S : Finset ℕ) (k p y : ℕ) : ℚ :=
  avg (fun x : Inputs K k y => bit (full (rows S k p x)))

def Q (K : Type) [Field K] [Fintype K] (S : Finset ℕ) (k p y : ℕ) : ℚ :=
  avg (fun x : Inputs K k y => bit (full (after (rows S k p x) (lastRow k p y x))))

def J (K : Type) [Field K] [Fintype K] (S : Finset ℕ) (k p y : ℕ) : ℚ :=
  avg (fun x : Inputs K k y => weight (rows S k p x) (lastRow k p y x))

lemma J_nonneg (K : Type) [Field K] [Fintype K] : 0 ≤ J K S k p y :=
  avg_nonneg _ fun _ => mul_nonneg (pow_nonneg (order_pos K).le _) (bit_nonneg _)


def test (a : ↥S → K) (j : ℕ) (x : Inputs K k y) : K :=
  read p x (y+j) - ∑ i : ↥S, a i * read p x (i.val+j)

lemma cost_fixed (a : ↥S → K) (hS : ∀ i ∈ S, i < y) (hp : p ≤ y) :
    avg (fun x : Inputs K k y =>
      bit ((rows S k p x).vecMulLinear a = lastRow k p y x)) = (order K)⁻¹ ^ k := by
  have h : ∀ x : Inputs K k y,
      (rows S k p x).vecMulLinear a = lastRow k p y x ↔
      ∀ j ∈ range k, test S k p y a j x = 0 := by
    intro x
    rw [funext_iff]
    simp only [test, mem_range, sub_eq_zero, Matrix.vecMulLinear_apply, vecMul, dotProduct,
      lastRow, rows]
    constructor
    · intro e j hj
      exact (e ⟨j,hj⟩).symm
    · intro e j
      exact (e j.val j.isLt).symm
  simp_rw [h]
  have keep (l j : ℕ) (hle : l ≤ j) (x : Inputs K k y) (b : K) :
      (∑ i : ↥S, a i * read p (x + bump (y+j) b) (i.val+l)) =
      ∑ i : ↥S, a i * read p x (i.val+l) := by
    apply sum_congr rfl
    intro i _
    have hi := hS i i.property
    rw [read_bump_of_ne _ _ _ _ _ (by omega)]
  have ht := triangular (range k) (test S k p y a) (fun j b => bump (y+j) b) (by
    intro j hj x b
    rw [mem_range] at hj
    unfold test
    rw [keep j j le_rfl, read_bump _ _ (by omega) (by omega)]
    ring) (by
    intro j _ l _ hlt x b
    unfold test
    rw [keep l j hlt.le, read_bump_of_ne _ _ _ _ _ (by omega)])
  simpa only [card_range] using ht

/-- The exact law holds for any number of earlier windows at most the width. -/
theorem weighted_identity (K : Type) [Field K] [Fintype K]
    (hS : ∀ i ∈ S, i < y) (hp : p ≤ y) (hm : S.card ≤ k) :
    Q K S k p y = P K S k p y - (order K)⁻¹ ^ (k-S.card) + J K S k p y := by
  have h := sum_avg univ (fun (a : ↥S → K) (x : Inputs K k y) =>
    bit ((rows S k p x).vecMulLinear a = lastRow k p y x))
  have lhs : (∑ a : ↥S → K, avg (fun x : Inputs K k y => bit ((rows S k p x).vecMulLinear a = lastRow k p y x))) = ∑ _a : ↥S → K, (order K)⁻¹ ^ k := sum_congr rfl fun a _ => cost_fixed S k p y a hS hp
  have rhs := avg_congr _ _ (fun x : Inputs K k y => count_representations (rows S k p x) (lastRow k p y x))
  have hh := lhs.symm.trans (h.trans rhs)
  clear h lhs rhs
  have h := hh
  rw [avg_add, avg_sub, sum_const, card_univ, Fintype.card_fun, Fintype.card_coe,
      nsmul_eq_mul, Nat.cast_pow] at h
  change order K ^ S.card * _ = P K S k p y - Q K S k p y + J K S k p y at h
  have hz := (order_pos K).ne'
  have he : order K ^ S.card * (order K)⁻¹ ^ k = (order K)⁻¹ ^ (k-S.card) := by
    conv_lhs => rhs; rw [← Nat.add_sub_of_le hm, pow_add]
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow, one_mul]
  rw [he] at h
  linarith

end Anzis.Weighted
