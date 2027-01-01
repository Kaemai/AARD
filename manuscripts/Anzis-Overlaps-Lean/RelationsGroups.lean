import RelationsWindows

/-!
# Independent singletons and pairs over any finite field

The free case of Theorem 4 for groups of size at most two. A group denoted
by 0 is one uniform row. A positive entry d encodes two windows at distance
d. Each incoming group is sampled with a new independent tape, exactly as
after cutting the starts at distances at least the width.
-/

open Module Finset Submodule
open scoped Classical
noncomputable section
namespace Anzis.Relations

/-- Comparison probability. -/
def bench (q : ℕ) (k : ℕ) : ℚ :=
  ∏ j ∈ Finset.range k, (1 - 1 / (q : ℚ)^(j+1))

theorem bench_step (q k : ℕ) :
    bench q (k+1) = bench q k * (1 - 1 / (q : ℚ)^(k+1)) :=
  Finset.prod_range_succ _ _

theorem bench_pair (q k : ℕ) (hq : 1 < q) :
    bench q (k+2) = bench q k *
      ((1 - 1 / (q : ℚ)^(k+2)) * (1 - (q : ℚ) / (q : ℚ)^(k+2))) := by
  have hn : (q : ℚ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have he : (q : ℚ) / (q : ℚ)^(k+2) = 1 / (q : ℚ)^(k+1) := by
    rw [pow_succ _ (k+1)]
    field_simp
    rw [mul_comm]
  rw [bench_step q (k+1), bench_step, he]
  ring

theorem bench_pos (q k : ℕ) (hq : 1 < q) : 0 < bench q k := by
  refine Finset.prod_pos fun j _ => sub_pos.mpr ?_
  have hq' : (1 : ℚ) < q := by exact_mod_cast hq
  exact (div_lt_one (by positivity)).mpr (one_lt_pow₀ hq' (Nat.succ_ne_zero _))

/-- Number of rows remaining in the list of groups. -/
def rows : List ℕ → ℕ
  | [] => 0
  | d :: ds => (if d = 0 then 1 else 2) + rows ds

variable {K : Type*} [Field K] {n : ℕ}

/-- A group succeeds when each successive row increases the span. -/
def blockEvent (W : Submodule K (Fin n → K)) (d : ℕ) (x : Fin (n+d) → K) : Prop :=
  if d = 0 then first K n d x ∉ W else pairEvent W d x

/-- New span after processing the group, including both rows in a pair. -/
def extendSpan (W : Submodule K (Fin n → K)) (d : ℕ) (x : Fin (n+d) → K) :
    Submodule K (Fin n → K) :=
  let W' := insertRow W (first K n d x)
  if d = 0 then W' else insertRow W' (second K n d x)

theorem extend_dim (W : Submodule K (Fin n → K)) (d : ℕ) (x : Fin (n+d) → K)
    (h : blockEvent W d x) :
    finrank K (extendSpan W d x) = finrank K W + (if d = 0 then 1 else 2) := by
  by_cases hd : d = 0
  · simp only [blockEvent, if_pos hd] at h
    have he : extendSpan W d x = insertRow W (first K n d x) := by simp [extendSpan,hd]
    rw [he, insertRow_dim _ _ h, if_pos hd]
  · simp only [blockEvent, if_neg hd, pairEvent] at h
    have he : extendSpan W d x = insertRow (insertRow W (first K n d x)) (second K n d x) :=
      by simp [extendSpan,hd]
    rw [he, insertRow_dim _ _ h.2, insertRow_dim _ _ h.1, if_neg hd]

variable [Fintype K]

/-- Exact success probability by iterated uniform probability on independent
group tapes. Dependence at any step gives the value zero. -/
def completion : List ℕ → Submodule K (Fin n → K) → ℚ
  | [], _ => 1
  | d :: ds, W =>
    (∑ x : Fin (n+d) → K, bit (blockEvent W d x) * completion ds (extendSpan W d x)) /
      Fintype.card (Fin (n+d) → K)

/-- A singleton attains exactly the independent comparison factor on every
incoming quotient. -/
theorem singleton_prob (W : Submodule K (Fin n → K)) :
    prob (blockEvent W 0) =
      1 - 1 / (Fintype.card K : ℚ)^finrank K ((Fin n → K) ⧸ W) := by
  have hs := W.mkQ_surjective.comp (first_surjective K n 0)
  have h := zero_prob_compl (W.mkQ.comp (first K n 0)) hs
  simpa [blockEvent, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using h

/-- A lower bound for all continuations after success propagates through
the incoming group, without any assumption about the distribution of the
previous span. -/
theorem continuation (W : Submodule K (Fin n → K)) (d : ℕ) (ds : List ℕ)
    (c : ℚ) (h : ∀ x, blockEvent W d x → c ≤ completion ds (extendSpan W d x)) :
    c * prob (blockEvent W d) ≤ completion (d :: ds) W := by
  rw [completion, prob, ← mul_div_assoc, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : blockEvent W d x
  · simpa [bit,hx] using h x hx
  · simp [bit,hx]

omit [Fintype K] in
theorem quotient_dimension (W : Submodule K (Fin n → K)) (m : ℕ)
    (h : finrank K W + m = n) : finrank K ((Fin n → K) ⧸ W) = m := by
  have hdim := W.finrank_quotient_add_finrank
  rw [Module.finrank_pi, Fintype.card_fin] at hdim
  omega

/-- The comparison survives arbitrarily many incoming independent groups
of one or two rows, even with an arbitrary successful earlier span. -/
theorem completion_lower (ds : List ℕ) (W : Submodule K (Fin n → K))
    (h : finrank K W + rows ds = n) :
    bench (Fintype.card K) (rows ds) ≤ completion ds W := by
  induction ds generalizing W with
  | nil => simp [bench, completion, rows]
  | cons d ds ih =>
    have hdim := quotient_dimension W _ h
    rw [rows] at h hdim ⊢
    refine le_trans ?_ (continuation W d ds (bench (Fintype.card K) (rows ds)) ?_)
    · by_cases hd : d = 0
      · subst d
        simp only [if_true, add_comm 1 (rows ds)] at hdim ⊢
        rw [singleton_prob, hdim, bench_step]
      · simp only [if_neg hd, add_comm 2 (rows ds)] at hdim ⊢
        rw [bench_pair _ _ Fintype.one_lt_card]
        have g := windows_lower W d (Nat.pos_of_ne_zero hd)
        rw [hdim] at g
        have he : blockEvent W d = pairEvent W d := by funext x; simp [blockEvent, hd]
        rw [he]
        exact mul_le_mul_of_nonneg_left g (bench_pos _ _ Fintype.one_lt_card).le
    · intro x hx
      apply ih
      rw [extend_dim _ _ _ hx, add_assoc]
      exact h

/-- Free case of Theorem 4 with every group of size at most two. The
comparison needs no numerical lower bound on the width. -/
theorem free_groups (K : Type*) [Field K] [Fintype K] (ds : List ℕ) :
    bench (Fintype.card K) (rows ds) ≤
      completion ds (⊥ : Submodule K (Fin (rows ds) → K)) := by
  apply completion_lower
  simp

/-- If an overlapping pair is sampled first, the comparison is strict. -/
theorem free_pair_first (K : Type*) [Field K] [Fintype K] (n d : ℕ) (ds : List ℕ)
    (hn : rows ds + 2 = n) (hd : 0 < d) (hlt : d < n) :
    bench (Fintype.card K) n <
      completion (d :: ds) (⊥ : Submodule K (Fin n → K)) := by
  let W : Submodule K (Fin n → K) := ⊥
  have he : blockEvent W d = pairEvent W d := by funext x; simp [blockEvent, hd.ne']
  refine lt_of_lt_of_le ?_ (continuation W d ds (bench (Fintype.card K) (rows ds)) ?_)
  · have hb := bench_pair (Fintype.card K) (rows ds) Fintype.one_lt_card
    rw [hn] at hb
    rw [he, hb]
    exact mul_lt_mul_of_pos_left (windows_strict K n d hd hlt)
      (bench_pos _ _ Fintype.one_lt_card)
  · intro x hx
    apply completion_lower
    rw [extend_dim _ _ _ hx, if_neg hd.ne']
    simp [W, add_comm 2, hn]

end Anzis.Relations
