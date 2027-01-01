import JointSixTape
import JointSixRankOne
import JointSixNZ
import JointSixZeroRegular
import JointSixRoots

/-!
# Exact success probability for three pairs

For nonzero a, the exceptional c giving rank one is unique at every b.
On the other slices the Schur polynomial has a second critical root
except on two loci. Their intersection contributes a field-dependent term.
-/
noncomputable section
namespace Anzis.Joint
open Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]

private theorem six_nz_slice (a b c d : K) (ha : a ≠ 0) :
    sixCount a b c d =
      let q : ℚ := Fintype.card K
      (if c = b*b/a then sixBase q - q^4 + 3*q^3 - q^2 else sixBase q + q^3)
      + sixExtra a b c*q^2 := by
  dsimp only
  by_cases he : c = b*b/a
  · have hb : a*(b/a) = b := mul_div_cancel₀ _ ha
    have hc : a*(b/a)^2 = c := by rw [he]; field_simp; ring
    have h := six_rank_one_exact a (b/a) d ha
    rw [hb,hc] at h
    simp only [sixExtra,if_pos he,zero_mul,add_zero]
    exact h.symm
  · have h : b*b-a*c ≠ 0 := by
      intro e
      exact he ((eq_div_iff ha).mpr (by rw [mul_comm,← sub_eq_zero.mp e]))
    rw [six_nz_exact _ _ _ _ ha h]
    simp only [sixExtra,if_neg he]
    split <;> ring

private theorem six_nz_sum (a d : K) (ha : a ≠ 0) :
    (∑ b : K, ∑ c : K, sixCount a b c d) =
      let q : ℚ := Fintype.card K
      q * ((sixBase q - q^4 + 3*q^3 - q^2) + (q-1)*(sixBase q + q^3)) +
      (if (2:K)=0 then q*(q-1) else (q-1)*(q-2) + minusOneRoots K) * q^2 := by
  simp only [fun b c => six_nz_slice a b c d ha, sum_add_distrib, ← sum_mul,
    six_sum_cases, sum_const, card_univ, nsmul_eq_mul, six_extra_sum a ha]
  ring


private theorem six_z_sum (d : K) :
    (∑ b : K, ∑ c : K, sixCount 0 b c d) =
      let q : ℚ := Fintype.card K
      (q^6-q^5) + (q-1)*(sixBase q-q^4+2*q^3) +
        (q-1)*(q*(sixBase q+q^3)+(if (2:K)=0 then (q-1)*q^3 else 0)) := by
  let q : ℚ := Fintype.card K
  have f (b : K) :
      (∑ c : K, sixCount 0 b c d) =
      if b = 0 then (q^6-q^5) + (q-1)*(sixBase q-q^4+2*q^3)
      else q*(sixBase q+q^3)+(if (2:K)=0 then (q-1)*q^3 else 0) := by
    by_cases hb : b = 0
    · subst b
      have g (c : K) : sixCount 0 0 c d =
          if c = 0 then (q^6-q^5) else sixBase q-q^4+2*q^3 := by
        by_cases hc : c = 0
        · subst c; rw [if_pos rfl]; exact six_zero d
        · rw [if_neg hc]; exact six_same c d hc
      simp only [g, six_sum_cases, if_true,q]
    · rw [if_neg hb]
      by_cases ht : (2:K)=0 <;>
        simp [fun c => six_zero_regular b c d hb, ht, sum_add_distrib, ite_not, six_sum_cases,q] <;>
        ring
  simp only [f,six_sum_cases,q]


/-- Number of successes per fixed d and fixed unused digit. -/
theorem six_total (d : K) :
    (∑ a : K, ∑ b : K, ∑ c : K, sixCount a b c d) =
      let q : ℚ := Fintype.card K
      q^9-q^8-q^7+2*q^5-q^3 +
        if (2:K)=0 then 2*q^3*(q-1)^2
        else (q-1)*((q-1)*(q-2)+minusOneRoots K)*q^2 := by
  let q : ℚ := Fintype.card K
  let Z := ∑ b : K, ∑ c : K, sixCount 0 b c d
  let R := q * ((sixBase q - q^4 + 3*q^3 - q^2) + (q-1)*(sixBase q + q^3)) +
    (if (2:K)=0 then q*(q-1) else (q-1)*(q-2) + minusOneRoots K) * q^2
  have f (a : K) : (∑ b : K, ∑ c : K, sixCount a b c d) =
      if a = 0 then Z else R := by
    by_cases ha : a = 0
    · subst a; rw [if_pos rfl]
    · rw [if_neg ha]; exact six_nz_sum a d ha
  simp only [f, six_sum_cases]
  simp only [Z, R, q, six_z_sum, sixBase]
  split <;> ring

/-- Exact probability over every finite field. In odd characteristic the
arithmetic term counts roots of x² + 1 in the field. -/
theorem six_exact (K : Type*) [Field K] [Fintype K] :
    prob K 6 2 11 =
      let t := (Fintype.card K : ℚ)⁻¹
      if (2:K)=0 then 1-t-t^2+4*t^4-4*t^5+t^6
      else 1-t-t^2+3*t^4-4*t^5+4*t^6-2*t^7+minusOneRoots K*(t^6-t^7) := by
  have hq : (Fintype.card K : ℚ) ≠ 0 := by positivity
  rw [six_sum]
  simp only [six_total, sum_const,card_univ,nsmul_eq_mul]
  split <;> field_simp <;> ring

end Anzis.Joint
