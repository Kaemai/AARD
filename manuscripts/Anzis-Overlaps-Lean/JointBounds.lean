import JointFour
import JointBase
import JointEven
import JointOdd
import Mathlib.Tactic.IntervalCases

/-!
# What remains for Theorem 1 of Joint Ranks

The exact experiments are defined in JointWindows and JointCases. This
module proves the comparisons of all explicit rational lower bounds to the
independent benchmarks. The two assertions about the distributions that
are needed to apply these bounds are named propositions, never axioms.
-/

noncomputable section
namespace Anzis.Joint

/-- Sections 6 to 8. For r at least 12 a single tail polynomial suffices. -/
def evenBound (q r : ℕ) : ℚ :=
  if q = 2 then
    match r with
    | 2 => 7/16
    | 3 => 25/64
    | 4 => 45/128
    | 5 => 349/1024
    | 6 => 687/2048
    | 7 => 5451/16384
    | 8 => 19/64
    | 9 => 19/64
    | _ => 2413/8192
  else
    match r with
    | 2 => even2 q
    | 3 => even3 q
    | 4 => even4 q
    | 5 => even5 q
    | 6 => even6 q
    | 7 => even7 q
    | 8 => even8 q
    | 9 => even9 q
    | 10 => even10 q
    | 11 => even11 q
    | _ => evenTail q

/-- Section 9. A single tail polynomial suffices for u at least 8. -/
def oddBound (q u : ℕ) : ℚ :=
  if q = 2 then
    match u with
    | 1 => 3/8
    | 2 => 3/8
    | 3 => 45/128
    | 4 => 173/512
    | 5 => 77/256
    | 6 => 77/256
    | 7 => 77/256
    | _ => 2457/8192
  else
    match u with
    | 1 => odd1 q
    | 2 => odd2 q
    | 3 => odd3 q
    | 4 => odd4 q
    | 5 => end4 q
    | 6 => end5 q
    | 7 => end6 q
    | _ => oddTail q

set_option maxHeartbeats 2000000

theorem evenBound_gt (q r : ℕ) (hq : 1 < q) (hr : 2 ≤ r) :
    B q (min (2*r) 6) < evenBound q r := by
  unfold evenBound
  by_cases h : q = 2
  · subst q
    by_cases hs : r < 10
    · interval_cases r <;> norm_num [B]
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 10 ≤ r by omega)
      rw [min_eq_right (by omega),hk,add_comm 10]
      change B 2 6 < 2413/8192
      norm_num [B]
  · have hq3 : (3 : ℚ) ≤ q := by exact_mod_cast (show 3 ≤ q by omega)
    rw [if_neg h]
    by_cases hs : r < 12
    · interval_cases r
      · exact even2_gt _ hq3
      · exact even3_gt _ hq3
      · exact even4_gt _ hq3
      · exact even5_gt _ hq3
      · exact even6_gt _ hq3
      · exact even7_gt _ hq3
      · exact even8_gt _ hq3
      · exact even9_gt _ hq3
      · exact even10_gt _ hq3
      · exact even11_gt _ hq3
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 12 ≤ r by omega)
      rw [min_eq_right (by omega),hk,add_comm 12]
      exact evenTail_gt _ hq3

theorem oddBound_gt (q u : ℕ) (hq : 1 < q) (hu : 1 ≤ u) :
    B q (min (2*u+1) 5) < oddBound q u := by
  unfold oddBound
  by_cases h : q = 2
  · subst q
    by_cases hs : u < 8
    · interval_cases u <;> norm_num [B]
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 8 ≤ u by omega)
      rw [min_eq_right (by omega),hk,add_comm 8]
      change B 2 5 < 2457/8192
      norm_num [B]
  · have hq3 : (3 : ℚ) ≤ q := by exact_mod_cast (show 3 ≤ q by omega)
    rw [if_neg h]
    by_cases hs : u < 8
    · interval_cases u
      · exact odd1_gt _ hq3
      · exact odd2_gt _ hq3
      · exact odd3_gt _ hq3
      · exact odd4_gt _ hq3
      · exact end4_gt _ hq3
      · exact end5_gt _ hq3
      · exact end6_gt _ hq3
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 8 ≤ u by omega)
      rw [min_eq_right (by omega),hk,add_comm 8]
      exact oddTail_gt _ hq3

variable (K : Type*) [Field K] [Fintype K]

/-- The two boundary prescriptions agree at n = 2. -/
theorem two_exact :
    prob K 2 2 3 = B (Fintype.card K) 1 ∧ prob K 2 1 2 = B (Fintype.card K) 1 := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hh : Fintype.card K ^ 2 ≤ Fintype.card K ^ 3 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  have hne : (Fintype.card K : ℚ) ≠ 0 := by positivity
  simp only [prob, free_two_count, width_two_count, Nat.card_eq_fintype_card,
    Nat.cast_sub hh, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hq.le, Nat.cast_one, B,
    one_mul, pow_one]
  constructor <;> field_simp <;> ring

/-- These are precisely the unverified probability estimates used below.
Initial sizes r = 1, 2 and u = 1 are proved directly. -/
def EvenControl : Prop :=
  ∀ r : ℕ, 3 ≤ r → evenBound (Fintype.card K) r ≤ prob K (2*r) 2 (4*r-1)

def OddControl : Prop :=
  ∀ u : ℕ, 2 ≤ u → oddBound (Fintype.card K) u ≤ prob K (2*u+1) 2 (4*u+2)

def EvenClaim : Prop :=
  ∀ r : ℕ, 1 ≤ r → B (Fintype.card K) (min (2*r) 6) < prob K (2*r) 2 (4*r-1)

def OddClaim : Prop :=
  ∀ u : ℕ, 1 ≤ u → B (Fintype.card K) (min (2*u+1) 5) < prob K (2*u+1) 2 (4*u+2)

def OneFreeClaim : Prop :=
  ∀ u : ℕ, 1 ≤ u → B (Fintype.card K) (min (2*u+1) 5) < prob K (2*u+2) 1 (4*u+2)

theorem odd_iff_oneFree : OddClaim K ↔ OneFreeClaim K := by
  unfold OddClaim OneFreeClaim
  simp_rw [prob_complementary]

theorem initial_strict :
    B (Fintype.card K) 2 < prob K 2 2 3 ∧
    B (Fintype.card K) 2 < prob K 2 1 2 ∧
    B (Fintype.card K) 3 < prob K 3 2 6 ∧
    B (Fintype.card K) 3 < prob K 4 1 6 := by
  have hq : (1 : ℚ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card (α := K)
  rw [(two_exact K).1,(two_exact K).2,three_exact,four_exact]
  exact ⟨B_step _ hq 1,B_step _ hq 1,B_step _ hq 2,B_step _ hq 2⟩

/-- Conditional assembly of the three comparisons. -/
theorem paired_reduction (he : EvenControl K) (ho : OddControl K) :
    EvenClaim K ∧ OddClaim K ∧ OneFreeClaim K := by
  have odd : OddClaim K := by
    intro u hu
    rcases eq_or_lt_of_le hu with e | h
    · subst u
      exact (initial_strict K).2.2.1
    exact lt_of_lt_of_le (oddBound_gt _ u Fintype.one_lt_card hu) (ho u h)
  refine ⟨?_, odd, (odd_iff_oneFree K).mp odd⟩
  intro r hr
  rcases eq_or_lt_of_le hr with e | h
  · subst r
    exact (initial_strict K).1
  rcases eq_or_lt_of_le (show 2 ≤ r from h) with e | hg
  · subst r
    exact four_two_strict K
  exact lt_of_lt_of_le (evenBound_gt _ r Fintype.one_lt_card h) (he r hg)

end Anzis.Joint
