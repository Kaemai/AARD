import JointSixRegularFiber

/-! # Regular branch at width six -/

noncomputable section
namespace Anzis.Joint
open Matrix Finset
open scoped Classical
variable {K : Type*} [Field K]

set_option maxHeartbeats 900000 in
private theorem six_regular_schur (a b c v u w z e f g H i j l : K) :
    let D := b*b-a*c
    let A := (f*b-e*c)*u+(e*b-f*a)*w
    let B := (f*b-e*c)*v+(e*b-f*a)*z
    let C := (g*b-f*c)*u+(f*b-g*a)*w
    let E := (g*b-f*c)*v+(f*b-g*a)*z
    D * (!![u,v,b,a;w,z,c,b;j,i,f,e;l,j-a*i+g*H,g,f]).det =
      (D*j-A) * (D*j-A-a*(D*i-B)+(D*g*H+A-a*B-E)) - (D*i-B)*(D*l-C) := by
  simp only [six_four]
  ring

theorem six_regular_inner [Fintype K] (a b c d v u w : K) (h : b*b-a*c ≠ 0) :
    sixInner a b c d v u w =
      let q := (Fintype.card K : ℚ)
      q^3-q^2-q+q*sixδ (sixTheta a b c d v u w) := by
  let z := u-a*v+c*sixH a b c
  let e := v+(d-c*a)*a+c*b
  let f := u+(d-c*a)*b+c*c
  let g := w+(e-d*a)*b+d*c
  let A := (f*b-e*c)*u+(e*b-f*a)*w
  let B := (f*b-e*c)*v+(e*b-f*a)*z
  let C := (g*b-f*c)*u+(f*b-g*a)*w
  refine Eq.trans ?_ (six_regular_fiber _ a A B C (sixTheta a b c d v u w) h)
  unfold sixInner
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  have hh (x : K) : sixHit x = sixHit ((b*b-a*c)*x) := by simp [sixHit, h]
  exact (hh _).trans (congrArg sixHit (six_regular_schur a b c v u w z e f g (sixH a b c) i j l))

/-- A single critical value of v can suppress the free coefficient w. -/
theorem six_theta_affine (a b c d v u w : K) :
    sixTheta a b c d v u w = sixTheta a b c d v u 0 +
      (a^3*b^2 - 2*a*b^3 - a*c^2 + 2*b^2*c - a^2*v)*w := by
  unfold sixTheta sixH
  ring


variable [Fintype K]

theorem six_theta_count (a b c d : K) (ha : a ≠ 0) :
    (Fintype.card K : ℚ)^2 - Fintype.card K ≤
      ∑ v, ∑ u, ∑ w, sixδ (sixTheta a b c d v u w) := by
  let T := a^3*b^2 - 2*a*b^3 - a*c^2 + 2*b^2*c
  have h (v u : K) : 1-(if v = T/a^2 then 1 else 0) ≤
      ∑ w, sixδ (sixTheta a b c d v u w) := by
    by_cases hv : v = T/a^2
    · rw [if_pos hv, sub_self]
      exact sum_nonneg fun _ _ => by unfold sixδ; split <;> simp
    · have hs : T-a^2*v ≠ 0 := by
        intro e
        apply hv
        rw [eq_div_iff (pow_ne_zero _ ha), mul_comm]
        exact (sub_eq_zero.mp e).symm
      have hx (w : K) : sixTheta a b c d v u w = 0 ↔
          w = -sixTheta a b c d v u 0 / (T-a^2*v) := by
        rw [six_theta_affine, eq_div_iff hs, mul_comm w, add_eq_zero_iff_neg_eq, eq_comm]
      simp [sixδ, hx, hv]
  refine le_trans ?_ (sum_le_sum fun v _ => sum_le_sum fun u _ => h v u)
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, sum_sub_distrib]
  simp
  exact le_of_eq (by ring)

theorem six_regular (a b c d : K) (h : b*b-a*c ≠ 0) :
    sixBase (Fintype.card K) +
      (if a = 0 then 0 else (Fintype.card K : ℚ)^3 - (Fintype.card K : ℚ)^2) ≤
      sixCount a b c d := by
  simp only [sixCount, fun v u w => six_regular_inner a b c d v u w h, sum_add_distrib,
    ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  let q := (Fintype.card K : ℚ)
  have he : q*(q*(q*(q^3-q^2-q))) = sixBase q := by unfold sixBase; ring
  rw [he]
  apply add_le_add_left
  by_cases ha : a = 0
  · rw [if_pos ha]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => by unfold sixδ; split <;> simp)
  · rw [if_neg ha]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
      (six_theta_count a b c d ha) (by positivity))

end Anzis.Joint

