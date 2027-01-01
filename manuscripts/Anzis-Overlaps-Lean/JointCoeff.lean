
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Conditional law of a coefficient of the graph

The three power series here are the normalized residue classes of Section 3.
The indeterminate X in Lean is w in the paper. Arbitrary perturbations
divisible by X^s preserve the history. The order-s update depends only
on the three new scalars and gives a bijection onto the trace fiber.
-/

noncomputable section

namespace Anzis.Joint
open PowerSeries Matrix

variable {K : Type*} [Field K]

/-- First coordinate of the solution of R + X c N = u, a R + N = v. -/
def solveTop (a c u v : PowerSeries K) :=
  (u - X*c*v) * (1-X*c*a)⁻¹

theorem solveTop_eq (a c u v : PowerSeries K) :
    solveTop a c u v + X*c*(v - a*solveTop a c u v) = u := by
  have h : constantCoeff K (1-X*c*a) ≠ 0 := by simp
  have e := (eq_mul_inv_iff_mul_eq (φ₁ := solveTop a c u v)
    (φ₂ := u-X*c*v) h).mp rfl
  linear_combination e

theorem solveTop_unique (a c u v r : PowerSeries K)
    (h : r + X*c*(v-a*r) = u) : r = solveTop a c u v := by
  have hn : constantCoeff K (1-X*c*a) ≠ 0 := by simp
  apply (eq_mul_inv_iff_mul_eq hn).mpr
  linear_combination h

@[simp] theorem solveTop_const (a c u v : PowerSeries K) :
    constantCoeff K (solveTop a c u v) = constantCoeff K u := by
  simp [solveTop]

/-- Exact quotient of a graph difference by an arbitrary perturbation factor. -/
def topChange (a c u v t A C' U V : PowerSeries K) :=
  solveTop (a+t*A) (c+t*C') (U - X*C'*(v-a*solveTop a c u v))
    (V-A*solveTop a c u v)

@[simp] theorem topChange_const (a c u v t A C' U V : PowerSeries K) :
    constantCoeff K (topChange a c u v t A C' U V) = constantCoeff K U := by
  simp [topChange]

theorem solveTop_change (a c u v t A C' U V : PowerSeries K) :
    solveTop (a+t*A) (c+t*C') (u+t*U) (v+t*V) =
      solveTop a c u v + t * topChange a c u v t A C' U V := by
  let r := solveTop a c u v
  have h : topChange a c u v t A C' U V +
      X*(c+t*C')*(V - A*r - (a+t*A)*topChange a c u v t A C' U V) =
        U - X*C'*(v-a*r) := solveTop_eq ..
  symm
  apply solveTop_unique
  unfold r at h
  linear_combination solveTop_eq a c u v + t*h

theorem solveTop_coeff (a c u v A C' U V : PowerSeries K) (s : ℕ) :
    coeff K s (solveTop (a+X^s*A) (c+X^s*C') (u+X^s*U) (v+X^s*V)) =
      coeff K s (solveTop a c u v) + constantCoeff K U := by
  rw [solveTop_change, map_add, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    coeff_zero_eq_constantCoeff, topChange_const]

/-- The manuscript's R,L,N,M. The first two entries of GT are certified by
solveTop_eq and the second row is built into the definition. -/
def graphT (a b c : PowerSeries K) : Matrix (Fin 2) (Fin 2) (PowerSeries K) :=
  let r := solveTop a c b c
  let l := solveTop a c a b
  !![r,l;c-a*r,b-a*l]

theorem graphT_eq (a b c : PowerSeries K) :
    !![1,X*c;a,1] * graphT a b c = !![b,a;c,b] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [graphT, Matrix.mul_apply, Fin.sum_univ_two, solveTop_eq]

/-- The coefficient U_s, in the frame obtained by multiplying T by A. -/
def graphU (a b c : PowerSeries K) (s : ℕ) : Matrix (Fin 2) (Fin 2) K :=
  let z := constantCoeff K a
  let r := solveTop a c b c
  let l := solveTop a c a b
  !![coeff K s r, coeff K s l;
     -2*z*coeff K s r - coeff K s (c-a*r), -2*z*coeff K s l - coeff K s (b-a*l)]

theorem graphU_eq (a b c : PowerSeries K) (s : ℕ) :
    graphU a b c s =
      !![1,0;-2*constantCoeff K a,-1] * (graphT a b c).map (coeff K s) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [graphU, graphT, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]

theorem graph_lower_coeff (a c u v A C' U V : PowerSeries K) (s : ℕ) (hs : 0 < s) :
    coeff K s (v+X^s*V - (a+X^s*A)*solveTop (a+X^s*A) (c+X^s*C') (u+X^s*U) (v+X^s*V)) =
      coeff K s (v-a*solveTop a c u v) +
        (constantCoeff K V - constantCoeff K A * constantCoeff K u -
          constantCoeff K a * constantCoeff K U) := by
  rw [solveTop_change]
  let r := solveTop a c u v
  let d := topChange a c u v (X^s) A C' U V
  have e : v+X^s*V - (a+X^s*A)*(r+X^s*d) =
      v-a*r + X^s*(V-A*r-(a+X^s*A)*d) := by ring
  rw [e, map_add, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    coeff_zero_eq_constantCoeff]
  simp [r,d,zero_pow hs.ne']

/-- Change of U_s for s > 0, with arbitrary higher coefficients. -/
theorem graphU_change (a b c A B C' : PowerSeries K) (s : ℕ) (hs : 0 < s) :
    graphU (a+X^s*A) (b+X^s*B) (c+X^s*C') s =
      graphU a b c s +
      !![constantCoeff K B,constantCoeff K A;
         constantCoeff K b * constantCoeff K A - constantCoeff K a * constantCoeff K B -
           constantCoeff K C', -constantCoeff K B] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [graphU, solveTop_coeff, graph_lower_coeff _ _ _ _ _ _ _ _ s hs,
      zero_pow hs.ne'] <;> ring

theorem graphU_trace_fixed (a b c A B C' : PowerSeries K) (s : ℕ) (hs : 0 < s) :
    trace (graphU (a+X^s*A) (b+X^s*B) (c+X^s*C') s) = trace (graphU a b c s) := by
  rw [graphU_change _ _ _ _ _ _ _ hs, trace_add]
  simp [trace_fin_two_of]


/-- Draw the three scalar coefficients at index s, written as increments
of any fixed reference extensions of the history. D includes the known
contribution of a normalized active frame. -/
def graphDraw (a b c : PowerSeries K) (s : ℕ) (D : Matrix (Fin 2) (Fin 2) K)
    (x : K × K × K) : Matrix (Fin 2) (Fin 2) K :=
  graphU (a+X^s*C K x.1) (b+X^s*C K x.2.1) (c+X^s*C K x.2.2) s + D

theorem graphDraw_eq (a b c : PowerSeries K) (s : ℕ) (hs : 0 < s)
    (D : Matrix (Fin 2) (Fin 2) K) (x : K × K × K) :
    graphDraw a b c s D x = graphU a b c s + D +
      !![x.2.1,x.1;constantCoeff K b*x.1-constantCoeff K a*x.2.1-x.2.2,-x.2.1] := by
  unfold graphDraw
  rw [graphU_change _ _ _ _ _ _ _ hs]
  simp only [constantCoeff_C]
  abel

/-- For any fixed history and any offset fixed before the draw, each
matrix of the requisite trace is obtained exactly once. -/
def graphDrawEquiv (a b c : PowerSeries K) (s : ℕ) (hs : 0 < s)
    (D : Matrix (Fin 2) (Fin 2) K) :
    (K × K × K) ≃ {Z : Matrix (Fin 2) (Fin 2) K //
      trace Z = trace (graphU a b c s + D)} where
  toFun x := ⟨graphDraw a b c s D x, by
    rw [graphDraw_eq _ _ _ _ hs, trace_add]
    simp [trace_fin_two_of]⟩
  invFun Z :=
    let M := Z.val - (graphU a b c s + D)
    (M 0 1, M 0 0, constantCoeff K b*M 0 1-constantCoeff K a*M 0 0-M 1 0)
  left_inv x := by
    dsimp only
    rw [graphDraw_eq _ _ _ _ hs, add_sub_cancel_left]
    simp
  right_inv Z := by
    rcases Z with ⟨Z,e⟩
    apply Subtype.ext
    change graphDraw _ _ _ _ _ _ = Z
    rw [graphDraw_eq _ _ _ _ hs]
    simp only [trace_fin_two, Matrix.add_apply] at e
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    linear_combination -e

/-- The affine fiber has cardinality q³. -/
theorem graphDraw_card [Finite K] (a b c : PowerSeries K) (s : ℕ) (hs : 0 < s)
    (D : Matrix (Fin 2) (Fin 2) K) :
    Nat.card {Z : Matrix (Fin 2) (Fin 2) K //
      trace Z = trace (graphU a b c s + D)} = (Nat.card K)^3 := by
  rw [Nat.card_congr (graphDrawEquiv a b c s hs D).symm, Nat.card_prod, Nat.card_prod]
  ring

end Anzis.Joint
