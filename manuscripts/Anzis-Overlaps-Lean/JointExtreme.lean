import JointMoment
import Mathlib.Tactic.Ring

/-!
# Extreme degrees via rectangular first moments

Use the original unit series, with no division or reciprocal transform.
At width n the left kernel always has at least q^(m-n) elements,
using natural subtraction. A drop of rank below min(m,n) contributes
at least (q-1) times this baseline in additional elements. Apply the
same moment twice, at widths m-b and m+b.
-/

namespace Anzis.Joint

open Finset
open scoped Classical

variable {K : Type*} [Field K] {m d : ℕ}

private theorem initial_segment (σ : Fin m → ℕ) (hs : StrictMono σ) (n : ℕ) :
    ∃ e, e ≤ m ∧ ∀ i, σ i < n ↔ i.val < e := by
  let S := univ.filter (fun i => n ≤ σ i)
  by_cases h : S.Nonempty
  · let j := S.min' h
    have big : n ≤ σ j := (mem_filter.mp (S.min'_mem h)).2
    refine ⟨j.val, j.isLt.le, ?_⟩
    intro i
    constructor
    · intro hi
      by_contra hn
      have hij : j ≤ i := Fin.le_def.mpr (le_of_not_gt hn)
      exact (not_le.mpr hi) (big.trans (hs.monotone hij))
    · intro hi
      by_contra hn
      have hij : j ≤ i := S.min'_le i (mem_filter.mpr ⟨mem_univ i, le_of_not_gt hn⟩)
      exact (not_le.mpr hi) hij
  · refine ⟨m,le_rfl,fun i => ⟨fun _ => i.isLt, fun _ => ?_⟩⟩
    exact lt_of_not_ge fun hi => h ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩

private theorem rank_excess {q n a : ℕ} (hq : 1 < q) (ha : a ≤ n) :
    q^(m-n) + (if a < min m n then (q-1)*q^(m-n) else 0) ≤ q^(m-a) := by
  split
  · rename_i h
    have big := Nat.pow_le_pow_right (by omega : 0 < q)
        (by omega : m-n+1 ≤ m-a)
    rw [pow_succ, mul_comm] at big
    rw [Nat.sub_mul, one_mul]
    have small := Nat.le_mul_of_pos_left (q^(m-n)) (by omega : 0 < q)
    omega
  · rw [add_zero]
    exact Nat.pow_le_pow_right (by omega) (by omega)

/-- Count the failures of maximal rectangular rank on the actual input tapes. -/
noncomputable def rankFailures (K : Type*) [Field K] (d n : ℕ) (σ : Fin m → ℕ) : ℕ :=
  Nat.card {x : Fin d → K // (sampled n σ x).rank < min m n}

/-- A rectangular tail inequality for arbitrary strictly increasing tests.
The power on the left has exponent the absolute distance from square. -/
theorem rectangular_rank_tail (K : Type*) [Field K] [Fintype K]
    (σ : Fin m → ℕ) (hs : StrictMono σ) (hb : ∀ i, σ i ≤ d) (n : ℕ) :
    rankFailures K d n σ * (Nat.card K - 1) * Nat.card K ^ ((m-n)+(n-m)) ≤
      Nat.card K ^ d := by
  have hq : 1 < Nat.card K := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  obtain ⟨e,he,cut⟩ := initial_segment σ hs n
  have h := sum_le_sum (s := univ) (fun (x : Fin d → K) _ =>
    rank_excess (m := m) hq (sampled n σ x).rank_le_width)
  rw [sum_add_distrib, sampled_moment K σ hs hb he cut, ← sum_filter, sum_const, sum_const,
    card_univ, smul_eq_mul, smul_eq_mul, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card (α := {x : Fin d → K // (sampled n σ x).rank < min m n}),
    Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card] at h
  unfold rankFailures
  rw [pow_add, ← mul_assoc, mul_assoc _ (Nat.card K - 1)]
  by_cases hd : d < n
  · have eq : e = m := by
      by_contra ne
      have a := (cut ⟨e, by omega⟩).mp (lt_of_le_of_lt (hb _) hd)
      simp at a
    rw [eq, Nat.sub_self, zero_mul, add_zero] at h
    have lo := Nat.le_mul_of_pos_right (Nat.card K^d)
      (pow_pos (by omega : 0 < Nat.card K) (m-n))
    have zero : Nat.card {x : Fin d → K // (sampled n σ x).rank < min m n} *
        ((Nat.card K - 1) * Nat.card K ^ (m - n)) = 0 := by omega
    rw [zero, zero_mul]
    exact Nat.zero_le _
  have upper := Nat.mul_le_mul_right (Nat.card K ^ (d-n))
    (Nat.sub_le (Nat.card K ^ m) (Nat.card K ^ e))
  have h' := h.trans (Nat.add_le_add_left upper _)
  rw [← pow_add, ← pow_add] at h'
  by_cases hn : n ≤ m
  · rw [Nat.sub_eq_zero_of_le hn, pow_zero, mul_one]
    rw [show m+(d-n) = d+(m-n) by omega] at h'
    omega
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hn), add_zero] at h'
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge hn)]
    have h'' := Nat.le_of_add_le_add_left h'
    refine (Nat.mul_le_mul_right (Nat.card K ^ (n-m)) h'').trans ?_
    rw [← pow_add, show m+(d-n)+(n-m) = d by omega]

/-- The exact positions 2,3,6,7,...,4s-2,4s-1 in the original series. -/
def pairedTests (s : ℕ) (i : Fin (2*s)) : ℕ := pairStart i.val + 2

/-- Rank at a variable degree cutoff n on the same original tape. -/
noncomputable def prefixRank (s n : ℕ) (x : Fin (4*s-1) → K) : ℕ :=
  (sampled n (pairedTests s) x).rank

def extremeEvent (s b : ℕ) (x : Fin (4*s-1) → K) : Prop :=
  prefixRank s (2*s-b) x < 2*s-b ∨ prefixRank s (2*s+b) x < 2*s

private theorem union_count {α : Type*} [Fintype α] (p q : α → Prop) :
    Nat.card {x // p x ∨ q x} ≤ Nat.card {x // p x} + Nat.card {x // q x} := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [filter_or]
  exact card_union_le _ _

/-- The extreme-degree probability bound as an unconditional union of
two rectangular rank tests. Dividing by q^(4s-1) (q-1) q^b gives the
probability bound 2q^(-b)/(q-1). -/
theorem extreme_rank_bound (K : Type*) [Field K] [Fintype K] (s b : ℕ) :
    Nat.card {x : Fin (4*s-1) → K // extremeEvent s b x} *
      (Nat.card K - 1) * Nat.card K ^ b ≤ 2 * Nat.card K ^ (4*s-1) := by
  have hs : StrictMono (pairedTests s) := by
    intro i j hij
    unfold pairedTests pairStart
    omega
  have hb : ∀ i, pairedTests s i ≤ 4*s-1 := by
    intro i
    unfold pairedTests pairStart
    omega
  have ineq (n : ℕ) := rectangular_rank_tail K _ hs hb n
  have up := ineq (2*s+b)
  rw [show (2*s-(2*s+b))+(2*s+b-2*s) = b by omega] at up
  have lo : rankFailures K (4*s-1) (2*s-b) (pairedTests s) *
      (Nat.card K - 1) * Nat.card K ^ b ≤ Nat.card K ^ (4*s-1) := by
    by_cases h : b ≤ 2*s
    · simpa only [show (2*s-(2*s-b))+(2*s-b-2*s) = b by omega] using ineq (2*s-b)
    · simp [rankFailures, Nat.sub_eq_zero_of_le (le_of_not_ge h)]
  let f := fun x : Fin (4*s-1) → K => prefixRank s (2*s-b) x < 2*s-b
  let g := fun x : Fin (4*s-1) → K => prefixRank s (2*s+b) x < 2*s
  have both : Nat.card {x : Fin (4*s-1) → K // extremeEvent s b x} ≤
      rankFailures K (4*s-1) (2*s-b) (pairedTests s) +
      rankFailures K (4*s-1) (2*s+b) (pairedTests s) := by
    unfold rankFailures
    rw [min_eq_right (Nat.sub_le _ _), min_eq_left (Nat.le_add_right _ _)]
    exact union_count f g
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ both)).trans
  rw [add_mul, add_mul, two_mul (Nat.card K ^ (4*s-1))]
  exact Nat.add_le_add lo up

end Anzis.Joint
