import Statement

namespace Restrictions
open Matrix
variable {ι : Type} [Fintype ι]

private theorem factor (H Q I : Table ι)
    [∀ i j, Fintype (H i j)] [∀ i j, Fintype (Q i j)] [∀ i j, Fintype (I i j)]
    (e : ∀ i j, H i j ≃ (Σ k, Q i k × I k j)) :
    sizes H = sizes Q * sizes I := by
  ext i j
  simp [sizes, Matrix.mul_apply, Fintype.card_congr (e i j),
        Fintype.card_sigma, Fintype.card_prod]

theorem detQuotient : RestrictionFormula := by
  intro ι ord fin z H G Q I J R fH fG fQ fI fJ fR h
  have low : (sizes Q).BlockTriangular OrderDual.toDual := by
    intro i j lt
    haveI := h.kernelDown i j lt
    simp [sizes]
  have up : (sizes I).BlockTriangular id := by
    intro i j lt
    haveI := h.injUp i j lt
    simp [sizes]
  have up' : (sizes J).BlockTriangular id := by
    intro i j lt
    have ne : j ≠ z := ne_of_lt (lt_of_lt_of_le lt (h.last i))
    haveI := h.injUp i j lt
    simp [sizes, Fintype.card_congr (h.sameTargets i j ne)]
  have dq : (sizes Q).det = 1 := by
    rw [det_of_lowerTriangular _ low]
    apply Finset.prod_eq_one
    intro i _
    haveI := h.zeroKernel i
    simp [sizes, Fintype.card_unique]
  have dh : (sizes H).det = ∏ i, (Fintype.card (I i i) : ℚ) := by
    rw [factor H Q I h.factorH, det_mul, dq, one_mul, det_of_upperTriangular up]
    rfl
  have hn : (sizes H).det ≠ 0 := by
    rw [dh]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    haveI := h.identity i
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨dh, hn, (div_eq_iff hn).mpr ?_⟩
  rw [dh, factor G Q J h.factorG, det_mul, dq, one_mul, det_of_upperTriangular up']
  have common : ∏ i ∈ Finset.univ.erase z, sizes J i i =
      ∏ i ∈ Finset.univ.erase z, (Fintype.card (I i i) : ℚ) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [sizes, Fintype.card_congr (h.sameTargets i i (Finset.mem_erase.mp hi).1)]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ z),
      ← Finset.prod_erase_mul _ (fun i => (Fintype.card (I i i) : ℚ)) (Finset.mem_univ z),
      common]
  have last : sizes J z z = (Fintype.card R : ℚ) * (Fintype.card (I z z) : ℚ) := by
    simp [sizes, Fintype.card_congr h.fibres, Fintype.card_prod]
  rw [last, mul_left_comm]

noncomputable section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable (A B : PartialMap K V)

private def identify (U : Submodule K V) (w : Ident A B U) :
    Ident A B U ≃ Ident A A A.dom where
  toFun e := ⟨e.val.trans w.val.symm, by
    constructor
    · intro x
      rw [LinearEquiv.trans_apply, w.property.1 (w.val.symm (e.val x)), LinearEquiv.apply_symm_apply]
      exact e.property.1 x
    · intro x hx
      have he := (e.property.1 x).mp hx
      have hw : w.val.symm (e.val x) ∈ A.dom := by
        rw [w.property.1, LinearEquiv.apply_symm_apply]
        exact he
      apply w.val.injective
      simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
        w.property.2 _ hw, e.property.2 _ hx]⟩
  invFun a := ⟨a.val.trans w.val, by
    constructor
    · intro x
      rw [LinearEquiv.trans_apply, ← w.property.1]
      exact a.property.1 x
    · intro x hx
      simp only [LinearEquiv.trans_apply, a.property.2 _ hx,
        w.property.2 _ ((a.property.1 x).mp hx)]⟩
  left_inv e := by apply Subtype.ext; apply LinearEquiv.ext; intro x; simp
  right_inv a := by apply Subtype.ext; apply LinearEquiv.ext; intro x; simp

private def imageData (e : Injections A B) : Σ U : Realized A B, Ident A B U.val := by
  let U := A.dom.map e.val.toLinearMap
  have le : U ≤ B.dom := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hy
    exact (e.property x hx).1
  have exactDom : ∀ x, x ∈ A.dom ↔ e.val x ∈ U := by
    intro x
    simp [U, Submodule.mem_map_equiv]
  let w : Ident A B U := ⟨e.val, exactDom, fun x hx => (e.property x hx).2⟩
  exact ⟨⟨U, le, ⟨w⟩⟩, w⟩

private def eraseDomain (p : Σ U : Realized A B, Ident A B U.val) : Injections A B :=
  ⟨p.2.val, fun x hx => ⟨p.1.property.1 ((p.2.property.1 x).mp hx), p.2.property.2 x hx⟩⟩

private def splitImage : Injections A B ≃ Σ U : Realized A B, Ident A B U.val where
  toFun := imageData A B
  invFun := eraseDomain A B
  left_inv _ := rfl
  right_inv p := by
    obtain ⟨⟨U,hU⟩,⟨e,hdom,hint⟩⟩ := p
    change ∀ x, x ∈ A.dom ↔ e x ∈ U at hdom
    have he : U = A.dom.map e.toLinearMap := by
      ext x
      rw [Submodule.mem_map_equiv, hdom, LinearEquiv.apply_symm_apply]
    subst U
    rfl

theorem fibre : FibreLaw := by
  intro K V field add module A B
  exact ⟨(splitImage A B).trans (Equiv.sigmaEquivProdOfEquiv fun U =>
    identify A B U.val (Classical.choice U.property.2))⟩

theorem main : Claims := ⟨detQuotient, fibre⟩
#print axioms main
end
end Restrictions
