import Statement

noncomputable section
open scoped Classical
open Fintype
namespace Anzis
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem Bad.mono {W U : Submodule K V} {A : V →ₗ[K] V}
    (h : Bad U A) (le : U ≤ W) : Bad W A := by
  obtain ⟨S, ne, sub, st⟩ := h
  exact ⟨S, ne, fun x hx => le (sub x hx), st⟩

theorem Bad.congr {W : Submodule K V} {A B : V →ₗ[K] V}
    (h : Bad W A) (eq : ∀ x ∈ W, A x = B x) : Bad W B := by
  obtain ⟨S, ne, sub, st⟩ := h
  exact ⟨S, ne, sub, fun x hx => (eq x (sub x hx)) ▸ st x hx⟩

variable (W : Submodule K V) (A : V →ₗ[K] V) (c : V →ₗ[K] K)

def D := (W ⊓ LinearMap.ker c) ⊓ W.comap A
abbrev X := {x : V // x ∈ W ∧ c x = 1}
def R (x : V) := W ⊓ W.comap (A - c.smulRight (A x))

theorem incidence {y : V} (h : ¬Bad (W ⊓ LinearMap.ker c) A)
    (hy : BadImage W A c y) : ∃ x : X W c, A x.val + y ∈ W := by
  obtain ⟨S, ne, sub, st⟩ := hy
  have he : ∃ v ∈ S, c v ≠ 0 := by
    by_contra! h0
    exact h ⟨S, ne, fun x hx => ⟨sub x hx, h0 x hx⟩, fun x hx => by
      simpa [h0 x hx] using st x hx⟩
  obtain ⟨v,hv,hcv⟩ := he
  refine ⟨⟨(c v)⁻¹ • v, W.smul_mem _ (sub _ hv), by simp [hcv]⟩, ?_⟩
  have hh := W.smul_mem (c v)⁻¹ (sub _ (st _ hv))
  change A ((c v)⁻¹ • v) + y ∈ W
  simpa [smul_add, smul_smul, hcv] using hh

theorem restrict_bad (x : X W c) {y : V} (hy : A x.val + y ∈ W)
    (hb : BadImage W A c y) : BadImage (R W A c x.val) A c y := by
  obtain ⟨S, ne, sub, st⟩ := hb
  refine ⟨S, ne, ?_, st⟩
  intro v hv
  refine ⟨sub v hv, ?_⟩
  change A v - c v • A x.val ∈ W
  have hh := W.sub_mem (sub _ (st v hv)) (W.smul_mem (c v) hy)
  simp only [LinearMap.add_apply, LinearMap.smulRight_apply, smul_add,
    add_sub_add_right_eq_sub] at hh
  exact hh

theorem recover_incidence (x : X W c) {y : V} (h : ¬Bad (W ⊓ LinearMap.ker c) A)
    (hy : BadImage (R W A c x.val) A c y) : A x.val + y ∈ W := by
  have hn : ¬Bad (R W A c x.val ⊓ LinearMap.ker c) A :=
    fun q => h (q.mono (inf_le_inf inf_le_left le_rfl))
  obtain ⟨v, hv⟩ := incidence _ A c hn hy
  have hv' : A v.val - c v.val • A x.val ∈ W := v.property.1.2
  rw [v.property.2, one_smul] at hv'
  have hsum := W.sub_mem hv.1 hv'
  simpa [add_sub_assoc, sub_sub_eq_add_sub, add_comm, add_left_comm, add_assoc] using hsum

variable [Fintype K] [Fintype V]

theorem card_R (x : X W c) : card (R W A c x.val) = card (D W A c) * card K := by
  rw [← card_prod]
  apply card_congr
  refine {
    toFun := fun v => (⟨v.val - (c v.val) • x.val, ?_⟩, c v.val)
    invFun := fun p => ⟨p.1.val + p.2 • x.val, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · refine ⟨⟨W.sub_mem v.property.1 (W.smul_mem _ x.property.1), ?_⟩, ?_⟩
    · simp [LinearMap.mem_ker, x.property.2]
    · change A (v.val - c v.val • x.val) ∈ W
      rw [map_sub, map_smul]
      exact v.property.2
  · have h0 : c p.1.val = 0 := p.1.property.1.2
    refine ⟨W.add_mem p.1.property.1.1 (W.smul_mem _ x.property.1), ?_⟩
    simp [Submodule.mem_comap, x.property.2, h0]
    exact p.1.property.2
  · intro v
    exact Subtype.ext (sub_add_cancel _ _)
  · intro p
    have h0 : c p.1.val = 0 := p.1.property.1.2
    apply Prod.ext
    · apply Subtype.ext
      simp [h0,x.property.2]
    · simp [h0,x.property.2]

theorem card_X (e : X W c) : card W = card (X W c) * card K := by
  rw [← card_prod]
  apply card_congr
  refine {
    toFun := fun v => (⟨v.val + (1 - c v.val) • e.val, ?_⟩, c v.val)
    invFun := fun p => ⟨p.1.val - (1 - p.2) • e.val, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · exact ⟨W.add_mem v.property (W.smul_mem _ e.property.1), by simp [e.property.2]⟩
  · exact W.sub_mem p.1.property.1 (W.smul_mem _ e.property.1)
  · intro v
    exact Subtype.ext (add_sub_cancel_right _ _)
  · intro p
    apply Prod.ext
    · apply Subtype.ext
      simp [p.1.property.2, e.property.2]
    · simp [p.1.property.2, e.property.2]

omit [Fintype K] in
theorem count_x (h : ¬Bad (W ⊓ LinearMap.ker c) A)
    (y : {y : V // BadImage W A c y}) :
    card {x : X W c // A x.val + y.val ∈ W} = card (D W A c) := by
  obtain ⟨e,he⟩ := incidence W A c h y.property
  apply card_congr
  refine {
    toFun := fun x => ⟨x.val.val - e.val, ?_⟩
    invFun := fun v => ⟨⟨v.val + e.val, ?_⟩, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · refine ⟨⟨W.sub_mem x.val.property.1 e.property.1,
        by simp [LinearMap.mem_ker, x.val.property.2, e.property.2]⟩, ?_⟩
    change A (x.val.val - e.val) ∈ W
    simpa using W.sub_mem x.property he
  · exact ⟨W.add_mem v.property.1.1 e.property.1, by
      have h0 : c v.val = 0 := v.property.1.2
      simp [h0, e.property.2]⟩
  · change A (v.val + e.val) + y.val ∈ W
    rw [map_add, add_assoc]
    exact W.add_mem v.property.2 he
  · intro x
    exact Subtype.ext (Subtype.ext (sub_add_cancel _ _))
  · intro v
    exact Subtype.ext (add_sub_cancel_right _ _)

omit [Fintype K] in
theorem restricted_count (x : X W c) (h : ¬Bad (W ⊓ LinearMap.ker c) A) :
    card {y : {y : V // BadImage W A c y} // A x.val + y.val ∈ W} =
      card {y : V // BadImage (R W A c x.val) A c y} := by
  apply card_congr
  exact {
    toFun := fun y => ⟨y.val.val, restrict_bad W A c x y.property y.val.property⟩
    invFun := fun y => ⟨⟨y.val, Bad.mono y.property inf_le_left⟩,
      recover_incidence W A c x h y.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

omit [Fintype K] in
theorem count_full (x : X W c) (h : R W A c x.val = W)
    (hs : ¬Bad (W ⊓ LinearMap.ker c) A) :
    card {y : V // BadImage W A c y} = card W := by
  have eq : ∀ y : V, BadImage W A c y ↔ A x.val + y ∈ W := by
    intro y
    constructor
    · intro hy
      exact recover_incidence W A c x hs (by rw [h]; exact hy)
    · intro hy
      refine ⟨W, ⟨x.val, x.property.1, ?_⟩, fun v hv => hv, ?_⟩
      · intro hx
        have hh := x.property.2
        simp [hx] at hh
      · intro v hv
        have hv' : v ∈ R W A c x.val := by rw [h]; exact hv
        have hv'' : A v - c v • A x.val ∈ W := hv'.2
        simpa [smul_add, ← add_assoc] using W.add_mem hv'' (W.smul_mem (c v) hy)
  apply card_congr
  exact {
    toFun := fun y => ⟨A x.val + y.val, (eq _).mp y.property⟩
    invFun := fun z => ⟨z.val - A x.val, (eq _).mpr (by simp)⟩
    left_inv := fun _ => Subtype.ext (by simp)
    right_inv := fun _ => Subtype.ext (by simp) }

theorem relation_card {L M : Type} [Fintype L] [Fintype M] (r : L → M → Prop)
    {a b : ℕ} (ha : ∀ x, card {y : M // r x y} = a)
    (hb : ∀ y, card {x : L // r x y} = b) : card L * a = card M * b := by
  have aux {P Q : Type} [Fintype P] [Fintype Q] (s : P → Q → Prop)
      {n : ℕ} (hs : ∀ x, card {y : Q // s x y} = n) :
      card P * n = ∑ x : P, ∑ y : Q, if s x y then 1 else 0 := by
    simp_rw [Finset.sum_boole, Nat.cast_id, ← card_subtype, hs]
    simp
  rw [aux r ha, aux (fun y x => r x y) hb, Finset.sum_comm]

omit [Fintype K] in
theorem card_lt_sub {U : Submodule K V} (sub : U ≤ W) (h : U ≠ W) :
    card U < card W := by
  apply Fintype.card_lt_of_injective_not_surjective _ (Submodule.inclusion_injective sub)
  intro surj
  apply h
  refine le_antisymm sub ?_
  intro x hx
  obtain ⟨v,hv⟩ := surj ⟨x,hx⟩
  have he : v.val = x := congrArg Subtype.val hv
  exact he ▸ v.property

/-- Count exceptional images by restricting to the domain of the next iterate. -/
theorem extension_aux (W : Submodule K V) (A : V →ₗ[K] V) (c : V →ₗ[K] K) (e : X W c) (h : ¬Bad (W ⊓ LinearMap.ker c) A) :
    card {y : V // BadImage W A c y} = card W := by
  have ha (x : X W c) :
      card {y : {y : V // BadImage W A c y} // A x.val + y.val ∈ W} =
      card (D W A c) * card K := by
    rw [restricted_count W A c x h, ← card_R W A c x]
    by_cases he : R W A c x.val = W
    · rw [he]
      exact count_full W A c x he h
    · have hx : x.val ∈ R W A c x.val :=
        ⟨x.property.1, by change A x.val - c x.val • A x.val ∈ W; simp [x.property.2]⟩
      exact extension_aux _ A c ⟨x.val,hx,x.property.2⟩
        (fun q => h (q.mono (inf_le_inf inf_le_left le_rfl)))
  have eq := relation_card
    (fun (x : X W c) (y : {y : V // BadImage W A c y}) => A x.val + y.val ∈ W)
    ha (count_x W A c h)
  apply Nat.eq_of_mul_eq_mul_right (card_pos (α := D W A c))
  rw [← eq, card_X W c e]
  simp [mul_assoc, mul_comm, mul_left_comm]
termination_by card W
decreasing_by exact card_lt_sub W inf_le_left he

theorem extension (K V : Type) [Field K] [Fintype K] [AddCommGroup V]
    [Module K V] [Fintype V] : ExtensionLaw K V := by
  rintro W A c ⟨e,he,hc⟩ h
  exact extension_aux W A c ⟨e,he,hc⟩ h

#print axioms extension
end Anzis
