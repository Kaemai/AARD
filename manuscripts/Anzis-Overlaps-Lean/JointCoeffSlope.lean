import JointCoeff
import JointTrace

/-!
# Affine variation of the next trace

A direct identity for the power series of traces avoids differentiation,
including in characteristic two. The slope is determined at degree one.
-/

noncomputable section
namespace Anzis.Joint
open PowerSeries Matrix

variable {K : Type*} [Field K]

def graphTraceSeries (a b c : PowerSeries K) :=
  let z := C K (constantCoeff K a)
  let r := solveTop a c b c
  let l := solveTop a c a b
  (a-z)*(l-z)-z*z + X*c*(z*(b-a*l)-(c-a*r))

theorem trace_graphU (a b c : PowerSeries K) (s : ℕ) :
    trace (graphU a b c s) = coeff K s (graphTraceSeries a b c) := by
  let z := C K (constantCoeff K a)
  let r := solveTop a c b c
  let l := solveTop a c a b
  have h : graphTraceSeries a b c = r-z*l-z*l-(b-a*l) := by
    change (a-z)*(l-z)-z*z+X*c*(z*(b-a*l)-(c-a*r)) = _
    have hr : r + X*c*(c-a*r) = b := solveTop_eq ..
    have hl : l + X*c*(b-a*l) = a := solveTop_eq ..
    linear_combination z*hl - hr
  rw [h]
  simp [graphU, z, r, l, trace_fin_two_of, coeff_C_mul]
  ring

private def traceChange (a b c A B C' t : PowerSeries K) :=
  let z := C K (constantCoeff K a)
  let r := solveTop a c b c
  let l := solveTop a c a b
  let dr := topChange a c b c t A C' B C'
  let dl := topChange a c a b t A C' A B
  let a' := a+t*A
  let c' := c+t*C'
  let V := z*(b-a*l)-(c-a*r)
  let dV := z*(B-A*l-a'*dl)-(C'-A*r-a'*dr)
  A*(l-z)+(a'-z)*dl + X*(C'*V+c'*dV)

private theorem traceChange_eq (a b c A B C' : PowerSeries K) (s : ℕ) (hs : 0 < s) :
    graphTraceSeries (a+X^s*A) (b+X^s*B) (c+X^s*C') =
      graphTraceSeries a b c + X^s * traceChange a b c A B C' (X^s) := by
  simp only [graphTraceSeries, traceChange, solveTop_change, map_add, map_mul, map_pow,
    constantCoeff_X, zero_pow hs.ne', zero_mul, add_zero]
  ring

/-- A representative of the slope modulo scalars. The bottom right
entry is fixed to zero since the current trace is fixed. -/
def graphSlope (a b c : PowerSeries K) : Matrix (Fin 2) (Fin 2) K :=
  let x := constantCoeff K a
  let y := constantCoeff K b
  let z := constantCoeff K c
  let u := x*(y-x*x) - (z-x*y)
  let v := coeff K 1 a + coeff K 1 (solveTop a c a b)
  !![3*x*z-x*u, z-u;v-2*z*x*x+y*u, 0]

theorem graph_slope (a b c A B C' : PowerSeries K) (s : ℕ) (hs : 2 ≤ s) :
    trace (graphU (a+X^s*A) (b+X^s*B) (c+X^s*C') (s+1)) - trace (graphU a b c (s+1)) =
      trace (graphSlope a b c *
        (graphU (a+X^s*A) (b+X^s*B) (c+X^s*C') s - graphU a b c s)) := by
  have h : 0 < s := by omega
  rw [trace_graphU, trace_graphU, traceChange_eq _ _ _ _ _ _ _ h, map_add, add_sub_cancel_left,
    coeff_X_pow_mul', if_pos (by omega), show s + 1 - s = 1 by omega,
    graphU_change _ _ _ _ _ _ _ h, add_sub_cancel_left]
  simp only [traceChange, graphSlope, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_sub, coeff_succ_X_mul,
    coeff_zero_eq_constantCoeff, map_mul, map_pow, constantCoeff_X, zero_pow h.ne',
    constantCoeff_C, solveTop_const, topChange_const, coeff_X_pow_mul', if_neg (by omega : ¬ s ≤ 1)]
  simp only [coeff_one_mul, map_add, map_sub, coeff_X_pow_mul', if_neg (by omega : ¬ s ≤ 1),
    coeff_C, map_mul, map_pow, constantCoeff_X, zero_pow h.ne',
    constantCoeff_C, solveTop_const, topChange_const, coeff_one_X]
  norm_num
  ring


/-- The affine law with a common constant for every continuation of
the series after the frozen prefix. -/
theorem graph_affine_trace (a b c : PowerSeries K) (s : ℕ) (hs : 2 ≤ s) :
    ∃ α : K, ∀ A B C' : PowerSeries K,
      trace (graphU (a+X^s*A) (b+X^s*B) (c+X^s*C') (s+1)) =
        α + trace (graphSlope a b c * graphU (a+X^s*A) (b+X^s*B) (c+X^s*C') s) := by
  refine ⟨trace (graphU a b c (s+1)) - trace (graphSlope a b c * graphU a b c s), ?_⟩
  intro A B C'
  have e := graph_slope a b c A B C' s hs
  rw [Matrix.mul_sub, trace_sub] at e
  linear_combination e

/-- The update in the normalized frame with the common offset now derived
from the input series. D and F are the known terms in Z and Z₁. -/
theorem graph_successive (a b c : PowerSeries K) (s : ℕ) (hs : 2 ≤ s)
    (p h j₀ D F : Matrix (Fin 2) (Fin 2) K) :
    ∃ η : K, ∀ A B C' : PowerSeries K,
      let U := graphU (a+X^s*A) (b+X^s*B) (c+X^s*C') s
      let V := graphU (a+X^s*A) (b+X^s*B) (c+X^s*C') (s+1)
      let Z := U+D
      let j := j₀+Z*h
      let κ := p-j₀+graphSlope a b c
      (p-h*Z)-j+graphSlope a b c = κ-h*Z-Z*h ∧
      trace (V+U*p+F-j*Z) = η + trace (κ*Z-h*Z^2) := by
  obtain ⟨α,hα⟩ := graph_affine_trace a b c s hs
  obtain ⟨η,hη⟩ := successive_traces p h j₀ (graphSlope a b c) D F α
  exact ⟨η, fun A B C' => hη _ _ (hα A B C')⟩

end Anzis.Joint
