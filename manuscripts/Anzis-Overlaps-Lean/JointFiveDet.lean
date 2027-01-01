import JointWindows
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-! Two successive cofactor expansions for the five-row experiment. -/
namespace Anzis.Joint
open Matrix
variable {K : Type*} [Field K]

set_option maxHeartbeats 2400000 in
theorem detFiveRaw (a b c d e f g h i j : K) :
    (windows 5 2 ![a,b,c,d,e,f,g,h,i,j]).det =
      let u := f-(d-c*a)*b-c*c
      let v := e-(d-c*a)*a-c*b
      let w := g-(e-d*a)*b-d*c
      let z := f-(e-d*a)*a-d*b
      let I := i-(h-g*a)*a-g*b
      let J := j-(h-g*a)*b-g*c
      (b*w-c*u)*I + (c*v-b*z)*J + f*(u*z-v*w) := by
  have hM : windows 5 2 ![a,b,c,d,e,f,g,h,i,j] =
      !![b,a,1,0,0;c,b,a,1,0;f,e,d,c,b;g,f,e,d,c;j,i,h,g,f] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hM, det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    det_succ_row_zero (n := 3), det_fin_three, submatrix_apply]
  change ((-1 : K)^0 * b * ((-1 : K)^0 * b * (d*d*f-d*c*g-c*e*f+c*c*h+b*e*g-b*d*h) +
      ((-1 : K)^1 * a * (e*d*f-e*c*g-c*f*f+c*c*i+b*f*g-b*d*i) +
      ((-1 : K)^2 * 1 * (e*e*f-e*c*h-d*f*f+d*c*i+b*f*h-b*e*i) +
      ((-1 : K)^3 * 0 * (e*e*g-e*d*h-d*f*g+d*d*i+c*f*h-c*e*i))))) +
    ((-1 : K)^1 * a * ((-1 : K)^0 * c * (d*d*f-d*c*g-c*e*f+c*c*h+b*e*g-b*d*h) +
      ((-1 : K)^1 * a * (f*d*f-f*c*g-c*g*f+c*c*j+b*g*g-b*d*j) +
      ((-1 : K)^2 * 1 * (f*e*f-f*c*h-d*g*f+d*c*j+b*g*h-b*e*j) +
      ((-1 : K)^3 * 0 * (f*e*g-f*d*h-d*g*g+d*d*j+c*g*h-c*e*j))))) +
    ((-1 : K)^2 * 1 * ((-1 : K)^0 * c * (e*d*f-e*c*g-c*f*f+c*c*i+b*f*g-b*d*i) +
      ((-1 : K)^1 * b * (f*d*f-f*c*g-c*g*f+c*c*j+b*g*g-b*d*j) +
      ((-1 : K)^2 * 1 * (f*f*f-f*c*i-e*g*f+e*c*j+b*g*i-b*f*j) +
      ((-1 : K)^3 * 0 * (f*f*g-f*d*i-e*g*g+e*d*j+c*g*i-c*f*j))))) +
    ((-1 : K)^3 * 0 * ((-1 : K)^0 * c * (e*e*f-e*c*h-d*f*f+d*c*i+b*f*h-b*e*i) +
      ((-1 : K)^1 * b * (f*e*f-f*c*h-d*g*f+d*c*j+b*g*h-b*e*j) +
      ((-1 : K)^2 * a * (f*f*f-f*c*i-e*g*f+e*c*j+b*g*i-b*f*j) +
      ((-1 : K)^3 * 0 * (f*f*h-f*e*i-e*g*h+e*e*j+d*g*i-d*f*j))))) +
    ((-1 : K)^4 * 0 * ((-1 : K)^0 * c * (e*e*g-e*d*h-d*f*g+d*d*i+c*f*h-c*e*i) +
      ((-1 : K)^1 * b * (f*e*g-f*d*h-d*g*g+d*d*j+c*g*h-c*e*j) +
      ((-1 : K)^2 * a * (f*f*g-f*d*i-e*g*g+e*d*j+c*g*i-c*f*j) +
      ((-1 : K)^3 * 1 * (f*f*h-f*e*i-e*g*h+e*e*j+d*g*i-d*f*j)))))))))) = _
  ring

end Anzis.Joint
