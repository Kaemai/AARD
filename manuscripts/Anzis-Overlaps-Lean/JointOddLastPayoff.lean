import JointOddLastAffine

/-!
# Exact conditional success on odd squares

A prefix with no eligible state has zero payoff. Otherwise the
two lowest vector coefficients determine whether success is random
or deterministic. No reduced frame or trace hypothesis is needed.
-/

noncomputable section
namespace Anzis.Joint
open Matrix Finset
open scoped Classical

private def threeDigits (K : Type*) : K × K × K ≃ (Fin 3 → K) where
  toFun := fun ⟨a,b,c⟩ => ![a,b,c]
  invFun := fun x => (x 0,x 1,x 2)
  left_inv := by rintro ⟨a,b,c⟩; rfl
  right_inv x := by funext i; fin_cases i <;> rfl

variable {K : Type*} [Field K] [Fintype K] (s : ℕ) (x : Fin (4*s-1) → K)

private theorem suffix_three :
    suffixSuccess K (2*s+1) 3 x =
      pivotMean (fun a b c : K =>
        pivotTick ((windows (2*s+1) 2 (Fin.append x ![a,b,c])).det ≠ 0)) := by
  unfold suffixSuccess pivotMean
  let p := fun y : Fin 3 → K => (windows (2*s+1) 2 (Fin.append x y)).det ≠ 0
  have h : (Nat.card {y // p y} : ℚ) = ∑ y, pivotTick (p y) := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype, ← sum_boole]
    apply sum_congr rfl
    intro y _
    by_cases hy : p y <;> simp [pivotTick,hy]
  rw [h,← Equiv.sum_comp (threeDigits K) (fun y => pivotTick (p y)),
    Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rfl

private theorem lastMean (A B C D : K) (h : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) :
    pivotMean (fun a b c => pivotTick (A*a+B*b+C*c+D ≠ 0)) =
      1-(Fintype.card K : ℚ)⁻¹ := by
  have g (u : K) : pivotTick (u ≠ 0) = 1 + pivotTick (u = 0) * (-1) := by
    by_cases hu : u = 0 <;> simp [pivotTick,hu]
  simp only [g,pivotMean_add,pivotMean_const,pivotMean_mul,terminal_affine _ _ _ D 0 h]
  ring

/-- The exact fraction of successful three-digit extensions of the
original prefix. A vector witnessing the hypothesis always exists
by odd_witness. -/
theorem odd_last_payoff (hs : 1 ≤ s) (v : Fin (2*s+1) → K)
    (hv : v ≠ 0) (hz : oddPrefixMap s x v = 0) :
    suffixSuccess K (2*s+1) 3 x =
      if terminalEligible (sortedDegree s x 0) (sortedDegree s x 1)
          (sortedDegree s x 2) (sortedDegree s x 3) then
        if v ⟨0,by omega⟩ = 0 ∧ v ⟨1,by omega⟩ = 0 then
          pivotTick (oddLastTest s x 0 v ≠ 0)
        else 1-(Fintype.card K : ℚ)⁻¹
      else 0 := by
  rw [suffix_three]
  simp only [fun y => odd_detect_iff s x y v hv hz]
  split
  · rename_i he
    simp only [he,true_and,fun a b c => odd_last_affine s x hs ![a,b,c] v]
    split
    · rename_i h
      have h₂ := odd_first_test s x hs v hz h.1 h.2
      simp only [h.1,h.2,h₂,zero_mul,zero_add,pivotMean_const]
    · rename_i hn
      refine lastMean (v ⟨2,by omega⟩) (v ⟨1,by omega⟩) (v ⟨0,by omega⟩) _ ?_
      by_cases hc : v ⟨0,by omega⟩ = 0
      · exact Or.inr (Or.inl fun hb => hn ⟨hc,hb⟩)
      · exact Or.inr (Or.inr hc)
  · rename_i he
    simp [he,pivotTick,pivotMean_const]

/-- A score depending only on the first 4s−1 random coefficients.
On eligible prefixes every choice of kernel witness gives this score,
since the proof above identifies it with the actual suffix fraction. -/
def oddScore (hs : 1 ≤ s) : ℚ :=
  let v := Classical.choose (odd_witness s x)
  if terminalEligible (sortedDegree s x 0) (sortedDegree s x 1)
      (sortedDegree s x 2) (sortedDegree s x 3) then
    if v ⟨0,by omega⟩ = 0 ∧ v ⟨1,by omega⟩ = 0 then
      pivotTick (oddLastTest s x 0 v ≠ 0)
    else 1-(Fintype.card K : ℚ)⁻¹
  else 0

theorem suffix_three_eq_score (hs : 1 ≤ s) :
    suffixSuccess K (2*s+1) 3 x = oddScore s x hs := by
  obtain ⟨hv,hz⟩ := Classical.choose_spec (odd_witness s x)
  exact odd_last_payoff s x hs _ hv hz

/-- Exact odd-width success probability using an average over the
prefix alone, in any finite field. -/
theorem odd_probability (K : Type*) [Field K] [Fintype K] (s : ℕ) (hs : 1 ≤ s) :
    prob K (2*s+1) 2 (4*s+2) =
      (∑ x : Fin (4*s-1) → K, oddScore s x hs) / (Fintype.card K : ℚ)^(4*s-1) := by
  rw [show 4*s+2 = 4*s-1+3 by omega,average_suffix]
  simp_rw [fun x => suffix_three_eq_score s x hs]

end Anzis.Joint
