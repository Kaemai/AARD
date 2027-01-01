import JointExtremeAverage
import JointBounds

/-!
# Fixed-horizon sufficient conditions for the two controls

The short ranges only have finitely many widths. Above those ranges
the continuation hypotheses use 32 or 44 fresh field elements for even
widths and 31 for odd widths. They apply to every retained prefix. The
number of possible prefixes is unbounded.
-/

namespace Anzis.Joint

noncomputable section
variable (K : Type*) [Field K] [Fintype K]

/-- Finite even range, with the binary cutoff two pairs earlier. -/
def EvenShort : Prop :=
  ∀ r : ℕ, 3 ≤ r → r < (if Fintype.card K = 2 then 10 else 12) →
    evenBound (Fintype.card K) r ≤ prob K (2*r) 2 (4*r-1)

/-- Finite odd range in all fields. -/
def OddShort : Prop :=
  ∀ u : ℕ, 2 ≤ u → u ≤ 7 →
    oddBound (Fintype.card K) u ≤ prob K (2*u+1) 2 (4*u+2)

/-- For nonbinary fields the conditional lower estimate is the polynomial
before the exceptional-prefix discount. The binary value is 19/64. -/
def EvenContinuation : Prop :=
  if Fintype.card K = 2 then
    ∀ s : ℕ, 2 ≤ s → ∀ x : Fin (4*s-1) → K, retained s 8 x →
      19/64 ≤ suffixSuccess K (2*(s+8)) 32 x
  else
    ∀ s : ℕ, 1 ≤ s → ∀ x : Fin (4*s-1) → K, retained s 10 x →
      evenTail (Fintype.card K) / retention (Fintype.card K) 10 ≤
        suffixSuccess K (2*(s+11)) 44 x

/-- Seven remaining pairs and one final row. -/
def OddContinuation : Prop :=
  if Fintype.card K = 2 then
    ∀ s : ℕ, 1 ≤ s → ∀ x : Fin (4*s-1) → K, retained s 7 x →
      39/128 ≤ suffixSuccess K (2*(s+7)+1) 31 x
  else
    ∀ s : ℕ, 1 ≤ s → ∀ x : Fin (4*s-1) → K, retained s 9 x →
      oddTail (Fintype.card K) / retention (Fintype.card K) 9 ≤
        suffixSuccess K (2*(s+7)+1) 31 x

theorem retention_positive (q : ℚ) (hq : 3 ≤ q) (b : ℕ) (hb : 1 ≤ b) :
    0 < retention q b := by
  have hi : q ≤ q^b := by
    simpa using pow_le_pow_right₀ (by linarith : 1 ≤ q) hb
  have hh : 2 < (q-1)*q^b := by nlinarith
  unfold retention
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr hh)

theorem even_control_of_prefixes (short : EvenShort K) (tail : EvenContinuation K) :
    EvenControl K := by
  intro r hr
  by_cases h : r < (if Fintype.card K = 2 then 10 else 12)
  · exact short r hr h
  unfold EvenContinuation at tail
  by_cases hq : Fintype.card K = 2
  · rw [if_pos hq] at h tail
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    have avg := retained_average K (2*((2+k)+8)) (2+k) 8 32 (19/64)
      (by norm_num) (tail (2+k) (by omega))
    rw [hq,show 4*(2+k)-1+32 = 4*(10+k)-1 by omega,
        show 2*((2+k)+8) = 2*(10+k) by omega] at avg
    rw [hq, show evenBound 2 (10+k) = 2413/8192 by rw [add_comm 10]; rfl]
    exact le_trans (by norm_num [retention]) avg
  · rw [if_neg hq] at h tail
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    have h₃ : (3:ℚ) ≤ Fintype.card K := by
      have : 1 < Fintype.card K := Fintype.one_lt_card
      exact_mod_cast (show 3 ≤ Fintype.card K by omega)
    have hrp := retention_positive _ h₃ 10 (by decide)
    have hV := lt_trans (B_pos _ (by linarith) _) (evenTail_gt _ h₃)
    have avg := retained_average K (2*((1+k)+11)) (1+k) 10 44 _ (div_nonneg hV.le hrp.le)
      (tail (1+k) (by omega))
    rw [mul_div_cancel₀ _ hrp.ne', show 4*(1+k)-1+44 = 4*(12+k)-1 by omega,
        show 2*((1+k)+11) = 2*(12+k) by omega] at avg
    have eq : evenBound (Fintype.card K) (12+k) = evenTail (Fintype.card K) := by
      unfold evenBound
      rw [if_neg hq, add_comm 12]
      rfl
    rw [eq]
    exact avg

theorem odd_control_of_prefixes (short : OddShort K) (tail : OddContinuation K) :
    OddControl K := by
  intro u hu
  by_cases h : u ≤ 7
  · exact short u hu h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 8 ≤ u by omega)
  unfold OddContinuation at tail
  by_cases hq : Fintype.card K = 2
  · rw [if_pos hq] at tail
    have avg := retained_average K (2*((1+k)+7)+1) (1+k) 7 31 (39/128)
      (by norm_num) (tail (1+k) (by omega))
    rw [hq,show 4*(1+k)-1+31 = 4*(8+k)+2 by omega,
        show 2*((1+k)+7)+1 = 2*(8+k)+1 by omega] at avg
    rw [hq, show oddBound 2 (8+k) = 2457/8192 by rw [add_comm 8]; rfl]
    exact le_trans (by norm_num [retention]) avg
  · rw [if_neg hq] at tail
    have h₃ : (3:ℚ) ≤ Fintype.card K := by
      have : 1 < Fintype.card K := Fintype.one_lt_card
      exact_mod_cast (show 3 ≤ Fintype.card K by omega)
    have hrp := retention_positive _ h₃ 9 (by decide)
    have hV := lt_trans (B_pos _ (by linarith) _) (oddTail_gt _ h₃)
    have avg := retained_average K (2*((1+k)+7)+1) (1+k) 9 31 _ (div_nonneg hV.le hrp.le)
      (tail (1+k) (by omega))
    rw [mul_div_cancel₀ _ hrp.ne',show 4*(1+k)-1+31 = 4*(8+k)+2 by omega,
        show 2*((1+k)+7)+1 = 2*(8+k)+1 by omega] at avg
    have eq : oddBound (Fintype.card K) (8+k) = oddTail (Fintype.card K) := by
      unfold oddBound
      rw [if_neg hq, add_comm 8]
      rfl
    rw [eq]
    exact avg

end
end Anzis.Joint
