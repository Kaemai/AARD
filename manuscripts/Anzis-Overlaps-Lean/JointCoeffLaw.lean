import JointCoeffSlope
import JointPivotCounts

/-!
# The joint law of a current discrepancy and its successor trace

Every event on the pair can be counted on one trace fiber with a fixed
offset. The trace-zero case has either uniform or deterministic marginals.
-/

noncomputable section
namespace Anzis.Joint
open PowerSeries Matrix

variable {K : Type*} [Field K]

private theorem linear_head_count (a b c t : K) (ha : a ≠ 0) :
    Nat.card {x : K × K × K // a*x.1+b*x.2.1+c*x.2.2 = t} = (Nat.card K)^2 := by
  let e : {x : K × K × K // a*x.1+b*x.2.1+c*x.2.2 = t} ≃ K × K := {
    toFun := fun x => x.val.2
    invFun := fun y => ⟨((t-b*y.1-c*y.2)/a,y), by
      dsimp
      rw [mul_div_cancel₀ _ ha]
      ring⟩
    left_inv := by
      rintro ⟨⟨x,y,z⟩,h⟩
      apply Subtype.ext
      dsimp at h ⊢
      congr 1
      apply (div_eq_iff ha).mpr
      linear_combination -h
    right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, pow_two]

private theorem linear_three_count (a b c t : K) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    Nat.card {x : K × K × K // a*x.1+b*x.2.1+c*x.2.2 = t} = (Nat.card K)^2 := by
  rcases h with ha|hb|hc
  · exact linear_head_count a b c t ha
  · let e : (K × K × K) ≃ K × K × K :=
      ⟨fun x => (x.2.1,x.1,x.2.2),fun x => (x.2.1,x.1,x.2.2),fun _ => rfl,fun _ => rfl⟩
    rw [← linear_head_count b a c t hb]
    apply Nat.card_congr
    refine Equiv.subtypeEquiv e ?_
    intro x
    dsimp [e]
    rw [add_comm (b*x.2.1)]
  · let e : (K × K × K) ≃ K × K × K :=
      ⟨fun x => (x.2.2,x.2.1,x.1),fun x => (x.2.2,x.2.1,x.1),fun _ => rfl,fun _ => rfl⟩
    rw [← linear_head_count c b a t hc]
    apply Nat.card_congr
    refine Equiv.subtypeEquiv e ?_
    intro x
    dsimp [e]
    ring_nf

/-- With zero trace of h and nonscalar remaining linear functional,
every next trace has exactly q² preimages. -/
theorem trace_fiber_uniform (k h : Matrix (Fin 2) (Fin 2) K) (d η target : K)
    (ht : trace h = 0) (hp : ∀ u : K, k-d • h ≠ u • (1 : Matrix (Fin 2) (Fin 2) K)) :
    Nat.card {Z : Matrix (Fin 2) (Fin 2) K // trace Z = d ∧
      η + trace (k*Z-h*Z^2) = target} = (Nat.card K)^2 := by
  let p := k-d • h
  have hn : p 0 0-p 1 1 ≠ 0 ∨ p 1 0 ≠ 0 ∨ p 0 1 ≠ 0 := by
    by_contra! H
    apply hp (p 1 1)
    change p = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sub_eq_zero.mp H.1,H.2.1,H.2.2]
  let Q := fun Z : Matrix (Fin 2) (Fin 2) K => η + trace (k*Z-h*Z^2) = target
  rw [← linear_three_count _ _ _ (target-η-p 1 1*d) hn]
  symm
  apply Nat.card_congr
  refine Equiv.trans ?_ (Equiv.subtypeSubtypeEquivSubtypeInter (fun Z => trace Z = d) Q)
  refine Equiv.subtypeEquiv (pivotChart d) ?_
  intro x
  dsimp only [Q]
  rw [trace_rewrite, (pivotChart d x).property, ht, zero_mul, add_zero]
  change _ ↔ η + trace (p * !![x.1,x.2.1;x.2.2,d-x.1]) = target
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  constructor <;> intro he <;> linear_combination he

/-- The exceptional scalar case is deterministic. -/
theorem trace_fiber_scalar (k h Z : Matrix (Fin 2) (Fin 2) K) (d η u : K)
    (ht : trace h = 0) (hp : k-d • h = u • (1 : Matrix (Fin 2) (Fin 2) K))
    (hZ : trace Z = d) :
    η + trace (k*Z-h*Z^2) = η + u*d := by
  rw [trace_rewrite, hZ, ht, zero_mul, add_zero, hp, Matrix.smul_mul, Matrix.one_mul,
    trace_smul, smul_eq_mul, hZ]

/-- The successor trace measured on the graph after inserting a new
triple into any fixed reference extension. -/
def graphNext (a b c : PowerSeries K) (s : ℕ) (p h j₀ D F : Matrix (Fin 2) (Fin 2) K)
    (x : K × K × K) : K :=
  let U := graphU (a+X^s*C K x.1) (b+X^s*C K x.2.1) (c+X^s*C K x.2.2)
  let Z := U s + D
  trace (U (s+1) + U s * p + F - (j₀+Z*h)*Z)

/-- A single offset works for all joint events, including those selecting
a given pivot pair and an allowed set of next traces. -/
theorem graph_joint_count (a b c : PowerSeries K) (s : ℕ) (hs : 2 ≤ s)
    (p h j₀ D F : Matrix (Fin 2) (Fin 2) K) :
    ∃ η : K, ∀ E : Matrix (Fin 2) (Fin 2) K → K → Prop,
      Nat.card {x : K × K × K // E (graphDraw a b c s D x) (graphNext a b c s p h j₀ D F x)} =
        Nat.card {Z : Matrix (Fin 2) (Fin 2) K // trace Z = trace (graphU a b c s + D) ∧
          E Z (η + trace ((p-j₀+graphSlope a b c)*Z-h*Z^2))} := by
  obtain ⟨η,hη⟩ := graph_successive a b c s hs p h j₀ D F
  refine ⟨η, fun E => ?_⟩
  apply Nat.card_congr
  refine Equiv.trans ?_ (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun Z => trace Z = trace (graphU a b c s + D))
    (fun Z => E Z (η + trace ((p-j₀+graphSlope a b c)*Z-h*Z^2))))
  refine Equiv.subtypeEquiv (graphDrawEquiv a b c s (by omega) D) ?_
  intro x
  have e : graphNext a b c s p h j₀ D F x =
      η + trace ((p-j₀+graphSlope a b c)*graphDraw a b c s D x-h*(graphDraw a b c s D x)^2) :=
    (hη (C K x.1) (C K x.2.1) (C K x.2.2)).2
  rw [e]
  rfl

end Anzis.Joint
