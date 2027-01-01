import JointCoeffLaw
import JointCoeffStep

/-!
# Joint counting on the original tape

A predicate may depend simultaneously on the current discrepancy and
the next trace, with the same offset for every possible predicate.
-/
noncomputable section
namespace Anzis.Joint
open Matrix PowerSeries

variable {K : Type*} [Field K] {r : ℕ}

def jetNext (x : ResidueLists K r) (s : ℕ) (p h j₀ D F : Matrix (Fin 2) (Fin 2) K) : K :=
  let U := graphU (jetSeries x.1) (jetSeries x.2.1) (jetSeries x.2.2)
  let Z := U s + D
  trace (U (s+1)+U s*p+F-(j₀+Z*h)*Z)

theorem jetNext_current (s : Fin r) (hs : 2 ≤ s.val) (x : ResidueLists K r)
    (y : ResidueLists K s.val) (hy : (splitLists s x).1 = y)
    (p h j₀ D F : Matrix (Fin 2) (Fin 2) K) :
    jetNext x s.val p h j₀ D F = graphNext (jetSeries y.1) (jetSeries y.2.1)
      (jetSeries y.2.2) s.val p h j₀ D F (splitLists s x).2.1 := by
  obtain ⟨A,hA,_⟩ := jetSeries_change s x.1 y.1 (congrArg Prod.fst hy)
  obtain ⟨B,hB,_⟩ := jetSeries_change s x.2.1 y.2.1 (congrArg (fun q => q.2.1) hy)
  obtain ⟨C',hC,_⟩ := jetSeries_change s x.2.2 y.2.2 (congrArg (fun q => q.2.2) hy)
  obtain ⟨η,hη⟩ := graph_successive (jetSeries y.1) (jetSeries y.2.1)
    (jetSeries y.2.2) s.val hs p h j₀ D F
  let t := (splitLists s x).2.1
  have h₁ := (hη A B C').2
  have h₂ := (hη (C K t.1) (C K t.2.1) (C K t.2.2)).2
  rw [←hA,←hB,←hC] at h₁
  let k := p-j₀+graphSlope (jetSeries y.1) (jetSeries y.2.1) (jetSeries y.2.2)
  have e : jetNext x s.val p h j₀ D F =
      η + trace (k*jetZ x s.val D-h*(jetZ x s.val D)^2) := h₁
  rw [e,jetZ_current s (by omega) x y hy D]
  exact h₂.symm

private theorem step_event_card {α β γ δ : Type*} (e : α ≃ β × γ × δ)
    (b : β) (P : γ → Prop) :
    Nat.card {x : α // (e x).1 = b ∧ P (e x).2.1} = Nat.card {u : γ // P u} * Nat.card δ := by
  let j : {x : α // (e x).1 = b ∧ P (e x).2.1} ≃ {u : γ // P u} × δ := {
    toFun := fun x => (⟨(e x.val).2.1,x.property.2⟩,(e x.val).2.2)
    invFun := fun u => ⟨e.symm (b,u.1.val,u.2), by simp [u.1.property]⟩
    left_inv := by
      rintro ⟨x,hx,_⟩
      apply Subtype.ext
      change e.symm (b,(e x).2.1,(e x).2.2) = x
      rw [← hx]
      exact e.symm_apply_apply x
    right_inv := by
      intro u
      apply Prod.ext
      · apply Subtype.ext
        simp
      · simp }
  rw [Nat.card_congr j,Nat.card_prod]

/-- Original-tape count for a joint event after fixing a normalized prefix.
Frame inputs are fixed before the new triple is revealed. -/
theorem tape_joint_count [Fintype K] (s : Fin r) (hs : 2 ≤ s.val)
    (y : ResidueLists K s.val) (p h j₀ D F : Matrix (Fin 2) (Fin 2) K) :
    ∃ η : K, ∀ E : Matrix (Fin 2) (Fin 2) K → K → Prop,
      Nat.card {x : Fin (4*r-1) → K // (tapeStep s x).1 = y ∧
        E (jetZ (normalizedTapeEquiv K r x).2 s.val D)
          (jetNext (normalizedTapeEquiv K r x).2 s.val p h j₀ D F)} =
      Nat.card {Z : Matrix (Fin 2) (Fin 2) K // trace Z = trace (jetZ y s.val D) ∧
        E Z (η + trace ((p-j₀+graphSlope (jetSeries y.1) (jetSeries y.2.1) (jetSeries y.2.2))*Z -
          h*Z^2))} * (Fintype.card K)^(r-1+3*(r-s.val-1)) := by
  obtain ⟨η,hη⟩ := graph_joint_count (jetSeries y.1) (jetSeries y.2.1) (jetSeries y.2.2)
    s.val hs p h j₀ D F
  refine ⟨η, fun E => ?_⟩
  let e := Equiv.ofBijective _ (tapeStep_bijective (K := K) s)
  let P := fun u : K × K × K =>
    E (graphDraw (jetSeries y.1) (jetSeries y.2.1) (jetSeries y.2.2) s.val D u)
      (graphNext (jetSeries y.1) (jetSeries y.2.1) (jetSeries y.2.2) s.val p h j₀ D F u)
  have rest : Nat.card (UnreadData K r s.val) = (Fintype.card K)^(r-1+3*(r-s.val-1)) := by
    classical
    simp only [Nat.card_eq_fintype_card,UnreadData,ResidueLists,Fintype.card_prod,
      Fintype.card_fun,Fintype.card_fin, ← pow_add]
    congr 1
    omega
  have result := step_event_card e y P
  unfold P at result
  rw [hη E,rest] at result
  refine Eq.trans ?_ result
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => and_congr_right fun hx => ?_)
  rw [jetZ_current s (by omega) _ y hx D,jetNext_current s hs _ y hx]
  rfl

end Anzis.Joint
