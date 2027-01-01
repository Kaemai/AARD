import JointSixBase

/-!
# Width six, rank-one upper block with a nonzero

At b = ar and c = ar², the exceptional inputs in the three intermediate
digits are two affine lines meeting at a point. Away from their union the
determinant is a nonconstant affine form in the three final digits.
-/
noncomputable section
namespace Anzis.Joint
open Matrix Finset
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]

private theorem six_one_hit (A B : K) (h : A ≠ 0) :
    ∑ x : K, sixHit (A*x+B) = (Fintype.card K : ℚ)-1 := by
  have e (x : K) : sixHit (A*x+B) = 1 - (if x = -B/A then 1 else 0) := by
    have m : A*x+B = 0 ↔ x = -B/A := by
      rw [eq_div_iff h, mul_comm x, eq_neg_iff_add_eq_zero]
    by_cases hx : A*x+B = 0
    · simp only [sixHit, if_pos hx, if_pos (m.mp hx), sub_self]
    · simp [sixHit,hx,mt m.mpr hx]
  simp [e, sum_sub_distrib]

private theorem six_affine_count (A B C T : K) (h : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) :
    ∑ i : K, ∑ j : K, ∑ l : K, sixHit (A*i+B*j+C*l+T) =
      (Fintype.card K : ℚ)^2 * ((Fintype.card K : ℚ)-1) := by
  rcases h with ha|hb|hc
  · have e (j l : K) : ∑ i : K, sixHit (A*i+B*j+C*l+T) = (Fintype.card K : ℚ)-1 := by
      simpa only [add_assoc] using six_one_hit A (B*j+C*l+T) ha
    rw [sum_comm]
    conv_lhs =>
      arg 2
      ext j
      rw [sum_comm]
    simp only [e, sum_const, card_univ, nsmul_eq_mul]
    ring
  · have e (i l : K) : ∑ j : K, sixHit (A*i+B*j+C*l+T) = (Fintype.card K : ℚ)-1 := by
      rw [← six_one_hit B (A*i+C*l+T) hb]
      apply sum_congr rfl
      intro j _
      congr 1
      ring
    conv_lhs =>
      arg 2
      ext i
      rw [sum_comm]
    simp only [e, sum_const, card_univ, nsmul_eq_mul]
    ring
  · have e (i j : K) : ∑ l : K, sixHit (A*i+B*j+C*l+T) = (Fintype.card K : ℚ)-1 := by
      rw [← six_one_hit C (A*i+B*j+T) hc]
      apply sum_congr rfl
      intro l _
      congr 1
      ring
    simp only [e,sum_const,card_univ,nsmul_eq_mul]
    ring

omit [Fintype K] in
/-- Coefficients after the first pivot. -/
theorem six_rank_one_det (a r v u w z e f g H i j l : K) :
    let R := w-r*u
    let S := z-r*v
    let Y := f-r*e
    let Z := g-r*f
    (!![u,v,a*r,a;w,z,a*r^2,a*r;j,i,f,e;l,j-a*i+g*H,g,f]).det =
      (-a*R*(Z+a*Y))*i + (a*(S*Z+R*Y))*j + (-a*Y*S)*l +
        (Z*(R*e*v-S*e*u) + Y*(R*(a*g*H-f*v)+S*f*u)) := by
  dsimp only
  rw [six_four]
  ring

omit [Fintype K] in
private theorem six_one_coefficients (a R S Y Z : K) (ha : a ≠ 0)
    (h₁ : ¬(R = 0 ∧ S = 0)) (h₂ : ¬(Y = 0 ∧ Z = 0)) :
    -a*R*(Z+a*Y) ≠ 0 ∨ a*(S*Z+R*Y) ≠ 0 ∨ -a*Y*S ≠ 0 := by
  by_cases hy : Y = 0
  · have hz : Z ≠ 0 := fun h => h₂ ⟨hy,h⟩
    by_cases hr : R = 0
    · have hs : S ≠ 0 := fun h => h₁ ⟨hr,h⟩
      right; left
      simp [hr,hs,hz,ha]
    · left
      simp [hy,ha,hr,hz]
  · by_cases hs : S = 0
    · have hr : R ≠ 0 := fun h => h₁ ⟨h,hs⟩
      right; left
      simp [ha,hy,hr,hs]
    · right; right
      simp [ha,hy,hs]


def sixDiff (a r v : K) := a*(v-a*r^2*(a-r)^2)

/-- Off two exceptional lines the last three digits give the full affine count. -/
theorem six_one_generic (a r d v u w : K) (ha : a ≠ 0)
    (h₁ : ¬(u = r*v + sixDiff a r v ∧ w = r*u))
    (h₂ : ¬(u = r*v ∧ w = r*u-r*sixDiff a r v)) :
    sixInner a (a*r) (a*r^2) d v u w =
      (Fintype.card K : ℚ)^2 * ((Fintype.card K : ℚ)-1) := by
  let H := sixH a (a*r) (a*r^2)
  let z := u-a*v+a*r^2*H
  let e := v+(d-a*r^2*a)*a+a*r^2*(a*r)
  let f := u+(d-a*r^2*a)*(a*r)+a*r^2*(a*r^2)
  let g := w+(e-d*a)*(a*r)+d*(a*r^2)
  have hRS : ¬ (w-r*u = 0 ∧ z-r*v = 0) := by
    rintro ⟨hr,hs⟩
    apply h₁
    refine ⟨?_,sub_eq_zero.mp hr⟩
    unfold z H sixH at hs
    unfold sixDiff
    linear_combination hs
  have hYZ : ¬ (f-r*e = 0 ∧ g-r*f = 0) := by
    rintro ⟨hy,hz⟩
    apply h₂
    unfold g f e at hz
    unfold f e at hy
    constructor
    · linear_combination hy
    · unfold sixDiff
      linear_combination hz
  have hh := six_one_coefficients a (w-r*u) (z-r*v) (f-r*e) (g-r*f) ha hRS hYZ
  simp only [sixInner, sixMat, six_rank_one_det]
  apply six_affine_count
  exact hh

/-- At either exceptional line the entire determinant, including its
constant term, vanishes. -/
theorem six_one_bad (a r d v u w : K)
    (h : (u = r*v + sixDiff a r v ∧ w = r*u) ∨ (u = r*v ∧ w = r*u-r*sixDiff a r v)) :
    sixInner a (a*r) (a*r^2) d v u w = 0 := by
  have vanish (i j l : K) : (sixMat a (a*r) (a*r^2) d v u w i j l).det = 0 := by
    let H := sixH a (a*r) (a*r^2)
    let z := u-a*v+a*r^2*H
    let e := v+(d-a*r^2*a)*a+a*r^2*(a*r)
    let f := u+(d-a*r^2*a)*(a*r)+a*r^2*(a*r^2)
    let g := w+(e-d*a)*(a*r)+d*(a*r^2)
    let M := !![u,v,a*r,a;w,z,a*r^2,a*r;j,i,f,e;l,j-a*i+g*H,g,f]
    change M.det = 0
    unfold M
    rw [six_rank_one_det]
    rcases h with ⟨hu,hw⟩ | ⟨hu,hw⟩
    · have hs : z-r*v = 0 := by
        unfold z H sixH
        unfold sixDiff at hu
        linear_combination hu
      simp [hs,sub_eq_zero.mpr hw]
    · have hy : f-r*e = 0 := by
        unfold f e
        linear_combination hu
      have hz : g-r*f = 0 := by
        unfold g f e
        unfold sixDiff at hw
        linear_combination hw
      simp [hy,hz]
  simp [sixInner,vanish,sixHit]

private def ix (x y : K) : ℚ := if x = y then 1 else 0

omit [Field K] in
private theorem ix_sum (y : K) : ∑ x : K, ix x y = 1 := by simp [ix]

private def sixMask (a r v u w : K) : ℚ :=
  1 - ix u (r*v+sixDiff a r v) * ix w (r*u)
    - ix u (r*v) * ix w (r*u-r*sixDiff a r v)
    + ix v (a*r^2*(a-r)^2) * ix u (r*v) * ix w (r*u)

private theorem sixMask_sum (a r : K) :
    ∑ v : K, ∑ u : K, ∑ w : K, sixMask a r v u w =
      (Fintype.card K : ℚ)^3 - 2*(Fintype.card K : ℚ) + 1 := by
  simp only [sixMask, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    ix_sum, sum_const, card_univ, nsmul_eq_mul, mul_one]
  ring

private theorem sixMask_exact (a r d v u w : K) (ha : a ≠ 0) :
    sixMask a r v u w * ((Fintype.card K : ℚ)^2 * ((Fintype.card K : ℚ)-1)) =
    sixInner a (a*r) (a*r^2) d v u w := by
  by_cases h : v = a*r^2*(a-r)^2
  · have eq : sixDiff a r v = 0 := by simp [sixDiff,h]
    by_cases h₁ : u = r*v
    · by_cases h₂ : w = r*u
      · have hm : sixMask a r v u w = 0 := by
          simp only [sixMask,eq,mul_zero,sub_zero,add_zero,ix,if_pos h,if_pos h₁,if_pos h₂]
          norm_num
        rw [hm,zero_mul,six_one_bad a r d v u w (Or.inl ⟨by simpa [eq] using h₁,h₂⟩)]
      · rw [six_one_generic a r d v u w ha (by simp [h₂]) (by simp [eq,h₂])]
        simp [sixMask,eq,ix,h₂]
    · rw [six_one_generic a r d v u w ha (by simp [eq,h₁]) (by simp [h₁])]
      simp [sixMask,eq,ix,h₁]
  · have eq : sixDiff a r v ≠ 0 := mul_ne_zero ha (sub_ne_zero.mpr h)
    by_cases h₁ : u = r*v + sixDiff a r v
    · have h₁' : u ≠ r*v := by simp [h₁,eq]
      by_cases h₂ : w = r*u
      · have hm : sixMask a r v u w = 0 := by
          simp only [sixMask,ix,if_pos h₁,if_pos h₂,if_neg h₁',if_neg h]
          ring
        rw [hm,zero_mul,six_one_bad a r d v u w (Or.inl ⟨h₁,h₂⟩)]
      · rw [six_one_generic a r d v u w ha (by simp [h₂]) (by simp [h₁'])]
        simp only [sixMask,ix,if_neg h₂,if_neg h₁',if_neg h]
        simp
    · by_cases h₂ : u = r*v
      · by_cases h₃ : w = r*u-r*sixDiff a r v
        · have hm : sixMask a r v u w = 0 := by
            simp only [sixMask,ix,if_neg h₁,if_pos h₂,if_pos h₃,if_neg h]
            ring
          rw [hm,zero_mul,six_one_bad a r d v u w (Or.inr ⟨h₂,h₃⟩)]
        · rw [six_one_generic a r d v u w ha (by simp [h₁]) (by simp [h₃])]
          simp only [sixMask,ix,if_neg h₁,if_neg h₃,if_neg h]
          simp
      · rw [six_one_generic a r d v u w ha (by simp [h₁]) (by simp [h₂])]
        simp [sixMask,ix,h₁,h₂,h]

/-- The rank-one branch of the width-six count. -/
theorem six_rank_one_exact (a r d : K) (ha : a ≠ 0) :
    sixBase (Fintype.card K) - (Fintype.card K : ℚ)^4 +
      3*(Fintype.card K : ℚ)^3 - (Fintype.card K : ℚ)^2 =
    sixCount a (a*r) (a*r^2) d := by
  let q : ℚ := Fintype.card K
  calc
    _ = (q^3 - 2*q + 1) * (q^2*(q-1)) := by unfold q sixBase; ring
    _ = (∑ v : K, ∑ u : K, ∑ w : K, sixMask a r v u w) * (q^2*(q-1)) := by
      rw [sixMask_sum]
    _ = _ := by
      simp only [sum_mul, sixCount]
      exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => sum_congr rfl fun w _ =>
        sixMask_exact a r d v u w ha

theorem six_rank_one (a r d : K) (ha : a ≠ 0) :
    sixBase (Fintype.card K) - (Fintype.card K : ℚ)^4 +
      3*(Fintype.card K : ℚ)^3 - (Fintype.card K : ℚ)^2 ≤
    sixCount a (a*r) (a*r^2) d :=
  (six_rank_one_exact a r d ha).le

end Anzis.Joint
