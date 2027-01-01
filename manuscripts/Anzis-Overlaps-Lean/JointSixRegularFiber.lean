import JointSixBase

/-! # Regular Schur complement at width six -/

noncomputable section
namespace Anzis.Joint
open Matrix Finset
open scoped Classical

variable {K : Type*} [Field K]

def sixδ (x : K) : ℚ := if x = 0 then 1 else 0

def sixTheta (a b c d v u w : K) : K :=
  let z := u-a*v+c*sixH a b c
  let e := v+(d-c*a)*a+c*b
  let f := u+(d-c*a)*b+c*c
  let g := w+(e-d*a)*b+d*c
  let A := (f*b-e*c)*u+(e*b-f*a)*w
  let B := (f*b-e*c)*v+(e*b-f*a)*z
  let E := (g*b-f*c)*v+(f*b-g*a)*z
  (b*b-a*c)*g*sixH a b c+A-a*B-E

private theorem six_linear [Fintype K] (T S : K) (hs : S ≠ 0) :
    (∑ x : K, sixHit (T-S*x)) = (Fintype.card K : ℚ)-1 := by
  have e (x : K) : sixHit (T-S*x) = 1 - (if x = T/S then 1 else 0) := by
    have he : T-S*x = 0 ↔ x = T/S := by
      rw [sub_eq_zero, eq_div_iff hs, mul_comm x S, eq_comm]
    by_cases h : x = T/S <;> simp [sixHit, he, h, mul_div_cancel₀ _ hs]
  simp [e, sum_sub_distrib]

private theorem six_quad [Fintype K] (D A H : K) (hd : D ≠ 0) :
    (∑ j : K, sixHit ((D*j-A) * (D*j-A+H))) =
    (Fintype.card K : ℚ) - 2 + sixδ H := by
  have e (j : K) : D*j-A = 0 ↔ j = A/D := by
    rw [sub_eq_zero, eq_div_iff hd, mul_comm j D]
  by_cases hh : H = 0
  · have he (j : K) : sixHit ((D*j-A)*(D*j-A+H)) = 1 - (if j = A/D then 1 else 0) := by
      by_cases hj : j = A/D <;> simp [sixHit, hh, e, hj]
    simp only [he]
    simp [sum_sub_distrib, sixδ, hh]
    ring
  · have e' (j : K) : D*j-A+H = 0 ↔ j = (A-H)/D := by
      rw [eq_div_iff hd, mul_comm j D]
      exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
    have he (j : K) : sixHit ((D*j-A)*(D*j-A+H)) =
        1 - (if j = A/D then 1 else 0) - (if j = (A-H)/D then 1 else 0) := by
      have hne : A/D ≠ (A-H)/D := by
        intro h
        apply hh
        have ha := (div_left_inj' hd).mp h
        linear_combination ha
      by_cases hj : j = A/D
      · simp [sixHit, e, e', hj, hne]
      · by_cases hj' : j = (A-H)/D <;> simp [sixHit, e, e', hj, hj', Ne.symm hne]
    simp only [he]
    simp [sum_sub_distrib, sixδ, hh]
    ring


/-- Count the regular fiber. For one value of i there are either one
or two bad values of j, each leaving l arbitrary. Every other i has
one bad l for each j. -/
theorem six_regular_fiber [Fintype K] (D a A B C H : K) (hd : D ≠ 0) :
    (∑ i : K, ∑ j : K, ∑ l : K,
        sixHit ((D*j-A) * (D*j-A-a*(D*i-B)+H) - (D*i-B)*(D*l-C))) =
      let q := (Fintype.card K : ℚ)
      q^3-q^2-q+q*sixδ H := by
  let q := (Fintype.card K : ℚ)
  have e (i : K) :
      (∑ j : K, ∑ l : K,
        sixHit ((D*j-A) * (D*j-A-a*(D*i-B)+H) - (D*i-B)*(D*l-C))) =
      q*(q-1) + (if i = B/D then q*(sixδ H-1) else 0) := by
    have hi : D*i-B = 0 ↔ i = B/D := by
      rw [sub_eq_zero, eq_div_iff hd, mul_comm i D]
    by_cases hb : i = B/D
    · simp only [hi.mpr hb, mul_zero, sub_zero, zero_mul, sum_const, nsmul_eq_mul, card_univ,
        ← mul_sum, six_quad D A H hd, if_pos hb]
      unfold q
      ring
    · have h (j : K) :
          (∑ l : K, sixHit ((D*j-A)*(D*j-A-a*(D*i-B)+H)-(D*i-B)*(D*l-C))) = q-1 := by
        have hn : D*i-B ≠ 0 := mt hi.mp hb
        unfold q
        rw [← six_linear ((D*j-A)*(D*j-A-a*(D*i-B)+H)+(D*i-B)*C)
          ((D*i-B)*D) (mul_ne_zero hn hd)]
        apply sum_congr rfl
        intro l _
        congr 1
        ring
      simp only [h, if_neg hb, sum_const, card_univ, nsmul_eq_mul, add_zero]
      rfl
  simp [e, sum_add_distrib, q]
  ring

end Anzis.Joint

