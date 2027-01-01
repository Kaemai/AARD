import RelationsPivot

/-!
# The full-span event and exchange of independent groups

The continuation that kills a dependent prefix is equivalent in the square
case to testing full span at the end. The latter presentation lets us
exchange two adjacent independent groups by interchanging two finite sums.
-/

open Finset Module Submodule
noncomputable section
namespace Anzis.Relations

variable {K : Type*} [Field K] {n : ℕ}

theorem insertRow_same (W : Submodule K (Fin n → K)) (u : Fin n → K) (hu : u ∈ W) :
    insertRow W u = W := sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hu)

theorem insert_le (W : Submodule K (Fin n → K)) (u : Fin n → K) :
    finrank K (insertRow W u) ≤ finrank K W + 1 := by
  by_cases h : u ∈ W
  · rw [insertRow_same _ _ h]
    omega
  · exact (insertRow_dim _ _ h).le

theorem extend_le (W : Submodule K (Fin n → K)) (d : ℕ) (x : Fin (n+d) → K) :
    finrank K (extendSpan W d x) ≤ finrank K W + (if d = 0 then 1 else 2) := by
  by_cases hd : d = 0
  · have he : extendSpan W d x = insertRow W (first K n d x) := by simp [extendSpan,hd]
    rw [he, if_pos hd]
    exact insert_le _ _
  · have he : extendSpan W d x = insertRow (insertRow W (first K n d x)) (second K n d x) :=
      by simp [extendSpan,hd]
    rw [he, if_neg hd]
    exact le_trans (insert_le _ _) (Nat.add_le_add_right (insert_le _ _) 1)

theorem extend_deficient (W : Submodule K (Fin n → K)) (d : ℕ) (x : Fin (n+d) → K)
    (h : ¬ blockEvent W d x) :
    finrank K (extendSpan W d x) < finrank K W + (if d = 0 then 1 else 2) := by
  by_cases hd : d = 0
  · have he : extendSpan W d x = insertRow W (first K n d x) := by simp [extendSpan,hd]
    simp only [blockEvent, if_pos hd, not_not] at h
    rw [he, if_pos hd, insertRow_same _ _ h]
    omega
  · have he : extendSpan W d x = insertRow (insertRow W (first K n d x)) (second K n d x) :=
      by simp [extendSpan,hd]
    rw [he, if_neg hd]
    simp only [blockEvent, if_neg hd, pairEvent] at h
    by_cases ha : first K n d x ∈ W
    · rw [insertRow_same _ _ ha]
      exact lt_of_le_of_lt (insert_le _ _) (Nat.lt_succ_self _)
    · have hb : second K n d x ∈ insertRow W (first K n d x) := by
        by_contra hn
        exact h ⟨ha,hn⟩
      rw [insertRow_same _ _ hb, insertRow_dim _ _ ha]
      omega

theorem extend_comm (W : Submodule K (Fin n → K)) (d e : ℕ)
    (x : Fin (n+d) → K) (y : Fin (n+e) → K) :
    extendSpan (extendSpan W d x) e y = extendSpan (extendSpan W e y) d x := by
  unfold extendSpan
  dsimp only
  split_ifs <;> unfold insertRow <;> ac_rfl

variable [Fintype K]

/-- Uniform averaging, on a separate tape for each incoming group. -/
def mean {X : Type*} [Fintype X] (f : X → ℚ) : ℚ := (∑ x, f x) / Fintype.card X

theorem mean_const {X : Type*} [Fintype X] [Nonempty X] (c : ℚ) :
    mean (fun _ : X => c) = c := by
  rw [mean, sum_const, card_univ, nsmul_eq_mul, mul_comm,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

theorem mean_comm {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → ℚ) :
    mean (fun x => mean (f x)) = mean (fun y => mean (fun x => f x y)) := by
  simp only [mean, ← Finset.sum_div]
  rw [Finset.sum_comm, div_right_comm]

/-- Test full span after all groups are inserted, even on deficient branches. -/
def attain : List ℕ → Submodule K (Fin n → K) → ℚ
  | [], W => bit (W = ⊤)
  | d :: ds, W => mean fun x : Fin (n+d) → K => attain ds (extendSpan W d x)

/-- A deficit can never disappear with fewer rows than the residual dimension. -/
theorem attain_zero (ds : List ℕ) (W : Submodule K (Fin n → K))
    (h : finrank K W + rows ds < n) : attain ds W = 0 := by
  induction ds generalizing W with
  | nil =>
    have hn : W ≠ ⊤ := by
      intro e
      rw [e, finrank_top, Module.finrank_pi, Fintype.card_fin, rows] at h
      omega
    simp [attain, bit, hn]
  | cons d ds ih =>
    rw [rows] at h
    have hz (x : Fin (n+d) → K) : attain ds (extendSpan W d x) = 0 := by
      apply ih
      have := extend_le W d x
      omega
    simp only [attain, hz, mean_const]

/-- Equivalence of the two descriptions at the square size. -/
theorem attain_eq (ds : List ℕ) (W : Submodule K (Fin n → K))
    (h : finrank K W + rows ds = n) : attain ds W = completion ds W := by
  induction ds generalizing W with
  | nil =>
    have hw : W = ⊤ := Submodule.eq_top_of_finrank_eq (by
      simpa [Module.finrank_pi, rows] using h)
    simp [attain, completion, bit, hw]
  | cons d ds ih =>
    rw [rows] at h
    rw [attain, mean, completion]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : blockEvent W d x
    · rw [ih _ (by rw [extend_dim _ _ _ hx, add_assoc]; exact h)]
      simp [bit,hx]
    · have hlt := extend_deficient W d x hx
      rw [attain_zero _ _ (by omega)]
      simp [bit,hx]

theorem attain_perm {ds es : List ℕ} (hp : ds.Perm es) (W : Submodule K (Fin n → K)) :
    attain ds W = attain es W := by
  induction hp generalizing W with
  | nil => rfl
  | cons d _ ih => simp only [attain, ih]
  | swap d e ds =>
    simp only [attain]
    rw [mean_comm]
    simp_rw [extend_comm W e d]
  | trans _ _ ih₁ ih₂ => exact (ih₁ W).trans (ih₂ W)

theorem rows_perm {ds es : List ℕ} (hp : ds.Perm es) : rows ds = rows es := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp [rows, ih]
  | swap => simp only [rows]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem singleton_equality (ds : List ℕ) (W : Submodule K (Fin n → K))
    (h : finrank K W + rows ds = n) (hs : ∀ d ∈ ds, d = 0) :
    completion ds W = bench (Fintype.card K) (rows ds) := by
  induction ds generalizing W with
  | nil => simp [completion, bench, rows]
  | cons d ds ih =>
    obtain rfl := hs d List.mem_cons_self
    have htail : ∀ e ∈ ds, e = 0 := fun e he => hs e (List.mem_cons_of_mem _ he)
    have he (x : Fin (n+0) → K) :
        bit (blockEvent W 0 x) * completion ds (extendSpan W 0 x) =
          bench (Fintype.card K) (rows ds) * bit (blockEvent W 0 x) := by
      by_cases hx : blockEvent W 0 x
      · rw [ih _ (by rw [extend_dim _ _ _ hx, add_assoc]; exact h) htail, mul_comm]
      · simp [bit,hx]
    have hdim := quotient_dimension W _ h
    rw [completion]
    simp_rw [he]
    rw [← Finset.mul_sum, mul_div_assoc]
    change bench _ _ * prob (blockEvent W 0) = _
    rw [singleton_prob, hdim, rows, if_pos rfl, add_comm 1, bench_step]

/-- The group order may be arbitrary. A pair at distance strictly below
the width gives a strict comparison. -/
theorem strict_of_pair (K : Type*) [Field K] [Fintype K] (ds : List ℕ)
    (hn : rows ds = n) (d : ℕ) (hd : d ∈ ds) (hd' : 0 < d) (hlt : d < n) :
    bench (Fintype.card K) n < attain ds (⊥ : Submodule K (Fin n → K)) := by
  have hp := List.perm_cons_erase hd
  have hm := (rows_perm hp).symm.trans hn
  rw [attain_perm hp, attain_eq _ _ (by simp [hm])]
  rw [rows, if_neg hd'.ne', add_comm] at hm
  exact free_pair_first K n d _ hm hd' hlt

end Anzis.Relations
