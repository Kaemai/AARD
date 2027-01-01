import JointWindows
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.BigOperators

/-! A four by four determinant after clearing the first two paired tests. -/
noncomputable section
namespace Anzis.Joint
open Matrix Finset
open scoped Classical

variable {K : Type*} [Field K]

def sixH (a b c : K) := c-2*a*b+a^3

def sixMat (a b c d v u w i j l : K) : Matrix (Fin 4) (Fin 4) K :=
  let z := u-a*v+c*sixH a b c
  let e := v+(d-c*a)*a+c*b
  let f := u+(d-c*a)*b+c*c
  let g := w+(e-d*a)*b+d*c
  let k := j-a*i+g*sixH a b c
  !![u,v,b,a; w,z,c,b; j,i,f,e; l,k,g,f]

def sixHit (x : K) : ℚ := if x = 0 then 0 else 1

def sixInner [Fintype K] (a b c d v u w : K) : ℚ :=
  ∑ i : K, ∑ j : K, ∑ l : K, sixHit (sixMat a b c d v u w i j l).det

def sixCount [Fintype K] (a b c d : K) : ℚ :=
  ∑ v : K, ∑ u : K, ∑ w : K, sixInner a b c d v u w

def sixBase (q : ℚ) := q^6-q^5-q^4

/-- Cofactor expansion used in each of the three rank branches. -/
theorem six_four (a b c d e f g h i j k l m n o p : K) :
    (!![a,b,c,d; e,f,g,h; i,j,k,l; m,n,o,p]).det =
    ((-1 : K)^0 * a * (f*k*p-f*l*o-g*j*p+g*l*n+h*j*o-h*k*n) +
      ((-1 : K)^1 * b * (e*k*p-e*l*o-g*i*p+g*l*m+h*i*o-h*k*m) +
      ((-1 : K)^2 * c * (e*j*p-e*l*n-f*i*p+f*l*m+h*i*n-h*j*m) +
      ((-1 : K)^3 * d * (e*j*o-e*k*n-f*i*o+f*k*m+g*i*n-g*j*m))))) := by
  rw [det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, det_fin_three, submatrix_apply]
  rfl

end Anzis.Joint
