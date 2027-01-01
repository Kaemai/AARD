import Mathlib.Data.Fintype.Units
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Algebra of the graph transform in Section 3 and of the successive
trace constraint in Section 4. No assertion of uniformity is needed here. -/

namespace Anzis.Joint

open Matrix

variable {R : Type*} [CommRing R]

/-- The second identity of (1) from the four entries of the equation
GT = [[b,a],[c,b]]. The coefficient ring can itself be a power series ring. -/
theorem graph_relation (a b c w r l n m : R)
    (h₁ : r + w*c*n = b) (h₂ : l + w*c*m = a)
    (h₃ : a*r + n = c) (h₄ : a*l + m = b) :
    (r-m) * (1-w*(r*m-l*n)) = l^2 - w*n^2 := by
  have e : r-m = a*l - w*c*n := by linear_combination h₁ - h₄
  have det : (r-m)*(r*m-l*n) = c*m*l - a*r*n := by
    linear_combination r*m*e + m*l*h₃ - r*n*h₂
  rw [mul_sub, mul_one, ← mul_assoc, mul_comm (r-m) w, mul_assoc, det, e]
  linear_combination -l*h₂ + w*n*h₃

/-- A fixed offset works for every next draw satisfying the affine
trace law (3) and the updates (5). Here U and V are consecutive
coefficients, Z = U + D and F is the known part of Z₁. -/
theorem successive_traces {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p h j₀ k D F : Matrix ι ι R) (α : R) :
    ∃ η : R, ∀ U V : Matrix ι ι R, trace V = α + trace (k*U) →
      let Z := U+D
      let j := j₀+Z*h
      let κ := p-j₀+k
      (p-h*Z)-j+k = κ-h*Z-Z*h ∧
      trace (V+U*p+F-j*Z) = η + trace (κ*Z-h*Z^2) := by
  refine ⟨α + trace F - trace (k*D) - trace (D*p), ?_⟩
  intro U V hV
  dsimp
  constructor
  · abel
  · let Z := U+D
    have cyc : trace (Z*h*Z) = trace (h*Z^2) := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm Z, Matrix.mul_assoc, pow_two]
    change trace (V+U*p+F-(j₀+Z*h)*Z) = _ + trace ((p-j₀+k)*Z-h*Z^2)
    rw [Matrix.add_mul j₀, Matrix.add_mul (p-j₀), Matrix.sub_mul]
    simp only [Matrix.trace_add, Matrix.trace_sub, cyc, hV]
    rw [Matrix.trace_mul_comm p Z]
    unfold Z
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
    ring

/-- Cayley–Hamilton gives the form used to bound the next trace. -/
theorem trace_rewrite (k h Z : Matrix (Fin 2) (Fin 2) R) :
    trace (k*Z-h*Z^2) =
      trace ((k - trace Z • h)*Z) + trace h * det Z := by
  simp only [pow_two, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  ring

section TraceVariation

variable {K : Type*} [Field K]

/-- In the chart of matrices with fixed trace d, the coefficient of
the lower left entry is p₁₂ − t b. -/
theorem trace_chart (p : Matrix (Fin 2) (Fin 2) K) (a b c d t : K) :
    trace (p * !![a,b;c,d-a]) + t * det !![a,b;c,d-a] =
      p 0 0*a + p 1 0*b + p 1 1*(d-a) + t*a*(d-a) + (p 0 1-t*b)*c := by
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  simp
  ring

/-- A nonzero trace of h guarantees at least q(q−1) preimages of
every target next trace among the q³ matrices of current trace d. -/
theorem trace_fiber_bound [Finite K] (k h : Matrix (Fin 2) (Fin 2) K)
    (d η target : K) (ht : trace h ≠ 0) :
    Nat.card K * (Nat.card K - 1) ≤ Nat.card
      {Z : Matrix (Fin 2) (Fin 2) K // trace Z = d ∧
        η + trace (k*Z-h*Z^2) = target} := by
  let p := k - d • h
  let f : K × Kˣ → {Z : Matrix (Fin 2) (Fin 2) K // trace Z = d ∧
      η + trace (k*Z-h*Z^2) = target} := fun x =>
    let a := x.1
    let u := x.2.val
    let b := (p 0 1 - u) / trace h
    let v := p 0 0*a + p 1 0*b + p 1 1*(d-a) + trace h*a*(d-a)
    let c := (target-η-v) / u
    ⟨!![a,b;c,d-a], by
      have tr : trace !![a,b;c,d-a] = d := by simp [trace_fin_two_of]
      refine ⟨tr, ?_⟩
      rw [trace_rewrite, tr, trace_chart]
      change η + (v + (p 0 1 - trace h * b)*c) = target
      have hb : p 0 1 - trace h * b = u := by
        unfold b
        rw [mul_div_cancel₀ _ ht, sub_sub_cancel]
      rw [hb]
      unfold c
      rw [mul_div_cancel₀ _ (show u ≠ 0 from x.2.ne_zero)]
      abel⟩
  have inj : Function.Injective f := by
    intro x y e
    have m := congrArg Subtype.val e
    apply Prod.ext
    · exact congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 0 0) m
    · apply Units.ext
      have eq : (p 0 1 - x.2.val) / trace h = (p 0 1 - y.2.val) / trace h :=
        congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 0 1) m
      have hdiv := congrArg (fun z => z * trace h) eq
      simpa [div_mul_cancel₀ _ ht] using hdiv
  have bound := Nat.card_le_card_of_injective _ inj
  rwa [Nat.card_prod, Nat.card_units] at bound

end TraceVariation

end Anzis.Joint
