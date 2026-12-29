import Verification

/-! Interpolation cost and the local implications used by the reduction. -/
namespace Edmonds.Hybrid
open LinearMap Module

def cost (d c : ℕ) := if d < c then c + 1 else 1

theorem cost_one (d c : ℕ) : cost d c ≤ (d + 2) ^ (c - d) := by
  induction c with
  | zero => simp [cost]
  | succ c ih =>
    by_cases h : d < c
    · have e : c + 1 - d = c - d + 1 := by omega
      rw [e, pow_succ]
      simp only [cost, if_pos h, if_pos (show d < c + 1 by omega)] at ih ⊢
      have ht := Nat.mul_le_mul ih (show 2 ≤ d + 2 by omega)
      omega
    by_cases eq : d = c
    · subst c
      simp [cost]
    · rw [show c + 1 - d = 0 by omega, pow_zero]
      simp [cost, show ¬ d < c + 1 by omega]

theorem with_target (d c : ℕ) : cost d (c + 1) ≤ (d + 2) * cost d c := by
  by_cases h : d < c
  · have hl := Nat.mul_le_mul_right (c + 1) (show 2 ≤ d + 2 by omega)
    simp only [cost, if_pos h, if_pos (show d < c + 1 by omega)]
    omega
  · simp only [cost, if_neg h, mul_one]
    split <;> omega

theorem grid (d c : ℕ) (others : List ℕ) :
    cost d (c + 1) * (others.map (cost d)).prod ≤
      (d + 2) * (cost d c * (others.map (cost d)).prod) ∧
    cost d c * (others.map (cost d)).prod ≤
      (d + 2) ^ ((c - d) + (others.map (fun a => a - d)).sum) := by
  constructor
  · rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (with_target d c)
  · rw [pow_add]
    apply Nat.mul_le_mul (cost_one d c)
    induction others with
    | nil => simp
    | cons a tail ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
      exact Nat.mul_le_mul (cost_one d a) ih

variable {K E ι : Type} [Field K] [AddCommGroup E] [Module K E]
    [Fintype ι] [DecidableEq ι]

/-- A nonsingular evaluation gives a new Krylov column, including at poles. -/
theorem escape [FiniteDimensional K E] (M : Matrix ι ι K) (j : ι)
    (L : (ι → K) →ₗ[K] E) (R : E →ₗ[K] (ι → K)) (A : E →ₗ[K] E) (t : E)
    (hl : L (Pi.single j 1) = 0)
    (hM : ∀ u, M.mulVec u = R (L u - A (L u) - u j • t))
    (nonzero : M.det ≠ 0) :
    ∃ k : ℕ, k < finrank K E ∧ (⇑A)^[k] t ∉ range L := by
  by_contra! h
  exact nonzero (sample_singular M j L R A t hl hM h)

/-- Singular symbolic borders and the selected equations force the true solution. -/
theorem closed_trial {J : Type} (D : E ≃ₗ[K] E) (L : (ι → K) →ₗ[K] E)
    (rows : J → E →ₗ[K] K) (selected : J → Prop) (t : E) (w : ι → K)
    (j : ι) (hw : w j = 1)
    (sep : ∀ u v, (∀ b, rows b u = rows b v) → u = v)
    (sel : ∀ b, selected b → rows b (D (L w)) = rows b t)
    (borders : ∀ b, ¬selected b → ∃ M : Matrix ι ι K,
      M.det = 0 ∧ (∀ i, i ≠ j → M.mulVec w i = 0) ∧
      (∀ z, z j = 0 → (∀ i, i ≠ j → M.mulVec z i = 0) → z = 0) ∧
      M.mulVec w j = rows b (D (L w)) - rows b t) :
    L w = D.symm t := by
  apply D.injective
  rw [D.apply_symm_apply]
  apply sep
  intro b
  by_cases hb : selected b
  · exact sel b hb
  obtain ⟨M, hd, checks, unique, last⟩ := borders b hb
  by_contra fail
  have hn : M.mulVec w j ≠ 0 := by rw [last]; exact sub_ne_zero.mpr fail
  apply (mulVec_inj M).mp _ hd
  intro v hv
  have hvw : v - v j • w = 0 := by
    apply unique
    · simp [hw]
    intro i hij
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hv]
    simp [checks i hij]
  have hvm : v = v j • w := sub_eq_zero.mp hvw
  have hh := congrFun hv j
  conv_lhs at hh => rw [hvm, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have hj : v j = 0 := (mul_eq_zero.mp hh).resolve_right hn
  rw [hvm, hj, zero_smul]

end Edmonds.Hybrid

#print axioms Edmonds.Hybrid.grid
#print axioms Edmonds.Hybrid.escape
#print axioms Edmonds.Hybrid.closed_trial
