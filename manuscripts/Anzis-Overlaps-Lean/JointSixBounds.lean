import JointSixExact
import JointBounds
import Mathlib.GroupTheory.OrderOfElement

/-! The first even control at three pairs uses only the tape count. -/
noncomputable section
namespace Anzis.Joint
variable (K : Type*) [Field K] [Fintype K]

theorem six_binary (h : Fintype.card K = 2) :
    prob K 6 2 11 = 25/64 := by
  have ht := Nat.cast_card_eq_zero K
  rw [h,Nat.cast_ofNat] at ht
  rw [six_exact]
  dsimp only
  rw [if_pos ht,h]
  norm_num

theorem six_uniform :
    let t := (Fintype.card K : ℚ)⁻¹
    1-t-t^2+2*t^4-t^6 ≤ prob K 6 2 11 := by
  have hq : (1:ℚ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card (α := K)
  let t := (Fintype.card K : ℚ)⁻¹
  have t0 : 0 < t := by unfold t; positivity
  have t1 : 0 < 1-t := sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)
  have t2 : 0 ≤ 1-2*t := by
    have q2 : (2 : ℚ) ≤ Fintype.card K :=
      by exact_mod_cast (show 2 ≤ Fintype.card K from Fintype.one_lt_card)
    rw [sub_nonneg]
    unfold t
    rwa [← div_eq_mul_inv,div_le_one (by positivity)]
  rw [six_exact]
  dsimp only
  split
  · apply sub_nonneg.mp
    convert (show 0 ≤ 2*t^4*(1-t)^2 by positivity) using 1
    unfold t
    ring
  · apply sub_nonneg.mp
    have h : 0 ≤ t^4*(1-t)*((1-t)*(1-2*t)+(minusOneRoots K : ℚ)*t^2) := by positivity
    convert h using 1
    unfold t
    ring

theorem six_control : evenBound (Fintype.card K) 3 ≤ prob K 6 2 11 := by
  by_cases h : Fintype.card K = 2
  · rw [six_binary K h,h]
    exact le_rfl
  apply le_trans _ (six_uniform K)
  have hq : (1:ℚ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card (α := K)
  have h1 : 0 < (Fintype.card K : ℚ)-1 := by linarith
  have h2 : 0 < 2*(Fintype.card K : ℚ)-1 := by linarith
  have he : evenBound (Fintype.card K) 3 = even3 (Fintype.card K) := by
    unfold evenBound
    rw [if_neg h]
  rw [he]
  unfold even3
  apply sub_nonneg.mp
  convert (show 0 ≤ ((Fintype.card K : ℚ)-1)*(2*(Fintype.card K : ℚ)-1) /
      (Fintype.card K : ℚ)^6 by positivity) using 1
  field_simp
  ring

theorem six_strict : B (Fintype.card K) 6 < prob K 6 2 11 :=
  lt_of_lt_of_le (evenBound_gt _ 3 Fintype.one_lt_card (by decide)) (six_control K)

theorem even_control_iff_from_four :
    EvenControl K ↔ ∀ r : ℕ, 4 ≤ r →
      evenBound (Fintype.card K) r ≤ prob K (2*r) 2 (4*r-1) := by
  refine ⟨fun H r hr => H r (by omega), fun H r hr => ?_⟩
  rcases eq_or_lt_of_le hr with e | h
  · subst r
    exact six_control K
  exact H r h

end Anzis.Joint
