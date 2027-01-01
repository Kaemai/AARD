import RelationsGroups

/-!
# Positive prescriptions in the first group

At most two rows use the prescribed part. The first row has a pivot and
each relation involving the second has probability at most q^(-n).
-/

open Finset Module Submodule
open scoped Classical
noncomputable section
namespace Anzis.Relations

variable {K : Type*} [Field K] {n d p : ℕ}

theorem first_nonzero (hp : 0 < p) (hp' : p ≤ n) (x : Fin (n+d) → K) :
    first K n d (tape p x) ≠ 0 := by
  let j : Fin n := ⟨p-1, by omega⟩
  have hj : (j : ℕ) + 1 = p := Nat.sub_add_cancel hp
  intro h
  have ht := congrFun h j
  simp [first, tape, hj] at ht

variable [Fintype K]

/-- Every line involving the second row either has probability q^(-n)
or is impossible, according to the location of the start d. -/
theorem pivot_line (hd : 0 < d) (hp' : p ≤ n) (a : K) :
    prob (fun x : Fin (n+d) → K =>
      second K n d (tape p x) - a • first K n d (tape p x) = 0) =
      if p ≤ d then 1 / (Fintype.card K : ℚ)^n else 0 := by
  let s : Fin 2 → ℕ := fun i => if i = 0 then 0 else d
  have hs : Function.Injective s := by
    intro i j hij
    dsimp [s] at hij
    split_ifs at hij <;> omega
  have hL : ∀ i, s i + n ≤ n + d := by
    intro i
    dsimp [s]
    split <;> omega
  let u : Fin 2 → K := fun i => if i = 0 then -a else 1
  have hu : u ≠ 0 := fun h => one_ne_zero (congrFun h 1)
  have he : (fun x : Fin (n+d) → K =>
      second K n d (tape p x) - a • first K n d (tape p x) = 0) =
      fun x => test s hL (line u) p x = 0 := by
    funext x
    have he' (b : Fin 1) (j : Fin n) : test s hL (line u) p x (b,j) =
        (second K n d (tape p x) - a • first K n d (tape p x)) j := by
      unfold test line
      rw [Fin.sum_univ_two]
      have h0 : pos s hL 0 j = (⟨j, by omega⟩ : Fin (n+d)) := Fin.ext (Nat.zero_add _)
      have h1 : pos s hL 1 j = (⟨d + (j : ℕ), by omega⟩ : Fin (n+d)) := rfl
      change u 0 * tape p x (pos s hL 0 j) + u 1 * tape p x (pos s hL 1 j) =
        second K n d (tape p x) j - a * first K n d (tape p x) j
      rw [h0, h1, show u 0 = -a by rfl, show u 1 = 1 by rfl, one_mul, neg_mul,
        sub_eq_add_neg, add_comm]
      rfl
    apply propext
    constructor
    · intro h
      funext ⟨b,j⟩
      exact (he' b j).trans (congrFun h j)
    · intro h
      funext j
      exact (he' 0 j).symm.trans (congrFun h (0,j))
  rw [he]
  split_ifs with h
  · have hcount := line_count s hs hL u p (by omega) ⟨1,h,one_ne_zero⟩
    have hc : (countTests s hL (line u) p : ℚ) * (Fintype.card K : ℚ)^n =
        (Fintype.card K : ℚ)^(n+d) := by exact_mod_cast hcount
    have hq : (Fintype.card K : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hsum : (∑ x, bit (test s hL (line u) p x = 0)) =
        (countTests s hL (line u) p : ℚ) := by
      unfold countTests
      rw [← Finset.sum_boole]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : test s hL (line u) p x = 0 <;> simp [bit, hx]
    unfold prob
    rw [hsum, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
      div_eq_div_iff (pow_ne_zero _ hq) (pow_ne_zero _ hq), one_mul]
    exact hc
  · have hl : ∀ i, u i ≠ 0 → s i < p := by
      intro i _
      dsimp [s]
      split <;> omega
    have he' := low_line_impossible s hs hL u p hp' hu hl
    simp [prob, bit, he']

/-- Exact two-row success probability in a pivot group. -/
theorem pivot_success (K : Type*) [Field K] [Fintype K] (hd : 0 < d)
    (hp : 0 < p) (hp' : p ≤ n) :
    prob (fun x : Fin (n+d) → K =>
      pairEvent (⊥ : Submodule K (Fin n → K)) d (tape p x)) =
      1 - (Fintype.card K : ℚ) * (if p ≤ d then 1 / (Fintype.card K : ℚ)^n else 0) := by
  have hb (x : Fin (n+d) → K) :
      bit (pairEvent (⊥ : Submodule K (Fin n → K)) d (tape p x)) =
        1 - ∑ a : K, bit (second K n d (tape p x) - a • first K n d (tape p x) = 0) := by
    let y := first K n d (tape p x)
    let z := second K n d (tape p x)
    have he : pairEvent (⊥ : Submodule K (Fin n → K)) d (tape p x) ↔ two K y z := by
      have h := two_iff (⊥ : Submodule K (Fin n → K)) y z
      simp only [two, ← map_smul, ← map_sub, ne_eq] at h
      simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_bot] at h
      simpa [pairEvent, y, z, two, ne_eq] using h.symm
    have hy : y ≠ 0 := first_nonzero hp hp' x
    rw [he, line_balance]
    simp [bit, hy]
    rfl
  calc
    _ = 1 - ∑ a : K, prob (fun x : Fin (n+d) → K =>
        second K n d (tape p x) - a • first K n d (tape p x) = 0) := by
      unfold prob
      simp_rw [hb]
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, sum_comm, sub_div,
        div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), Finset.sum_div]
    _ = _ := by
      simp_rw [pivot_line hd hp']
      rw [Finset.sum_const, card_univ, nsmul_eq_mul]

/-- Exact probability, with the first tape prescribed and all later tapes
independent. The first group is a singleton when d vanishes. -/
def prescribed (K : Type*) [Field K] [Fintype K] (n p d : ℕ) (ds : List ℕ) : ℚ :=
  let W : Submodule K (Fin n → K) := ⊥
  (∑ x : Fin (n+d) → K,
    bit (blockEvent W d (tape p x)) * completion ds (extendSpan W d (tape p x))) /
    Fintype.card (Fin (n+d) → K)

/-- Free specialization. -/
theorem prescribed_zero (K : Type*) [Field K] [Fintype K] (n d : ℕ) (ds : List ℕ) :
    prescribed K n 0 d ds = completion (d :: ds) (⊥ : Submodule K (Fin n → K)) := by
  have ht (x : Fin (n+d) → K) : tape 0 x = x := by funext i; simp [tape]
  simp only [prescribed, completion, ht]

/-- All positive prescriptions earn at least the stronger benchmark B_(n-1)
in the singleton and pair case. -/
theorem prescribed_stronger (K : Type*) [Field K] [Fintype K] (n p d : ℕ) (ds : List ℕ)
    (hn : rows (d :: ds) = n) (hp : 0 < p) (hp' : p ≤ n) :
    bench (Fintype.card K) (n-1) ≤ prescribed K n p d ds := by
  let W : Submodule K (Fin n → K) := ⊥
  let F := fun x : Fin (n+d) → K => blockEvent W d (tape p x)
  have hcont : bench (Fintype.card K) (rows ds) * prob F ≤ prescribed K n p d ds := by
    unfold prob prescribed
    rw [← mul_div_assoc, Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : F x
    · have he := extend_dim W d (tape p x) hx
      have hdim : finrank K (extendSpan W d (tape p x)) + rows ds = n := by
        rw [he]
        simpa [W,rows] using hn
      change bench _ _ * bit (F x) ≤ bit (F x) * completion ds _
      simpa [bit,hx] using completion_lower ds _ hdim
    · change bench _ _ * bit (F x) ≤ bit (F x) * completion ds _
      simp [bit,hx]
  apply le_trans _ hcont
  rw [rows] at hn
  by_cases hd : d = 0
  · have hF : ∀ x, F x := by
      intro x
      simpa [F, blockEvent, hd, W] using first_nonzero hp hp' x
    have he : prob F = 1 := by
      simp [prob, bit, hF, Fintype.card_ne_zero]
    rw [he, mul_one, show n - 1 = rows ds by rw [if_pos hd] at hn; omega]
  · have hF : F = fun x => pairEvent W d (tape p x) := by
      funext x
      simp [F, blockEvent, hd]
    rw [hF, pivot_success K (Nat.pos_of_ne_zero hd) hp hp']
    rw [if_neg hd] at hn
    have hn' : n-1 = rows ds + 1 := by omega
    have hq : (Fintype.card K : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [hn', bench_step]
    apply mul_le_mul_of_nonneg_left _ (bench_pos _ _ Fintype.one_lt_card).le
    split_ifs
    · have he : (Fintype.card K : ℚ)^n = (Fintype.card K : ℚ)^(rows ds + 1) *
          (Fintype.card K : ℚ) := by rw [← pow_succ, show rows ds + 1 + 1 = n by omega]
      rw [he]
      apply le_of_eq
      field_simp
      ring
    · rw [mul_zero, sub_zero]
      exact sub_le_self _ (by positivity)

end Anzis.Relations
