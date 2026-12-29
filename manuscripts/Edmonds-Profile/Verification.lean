import Statement
import Mathlib.Tactic.Abel

namespace Edmonds
open LinearMap Module

theorem rank_formula : RankFormula := by
  intro K P B E A _ _ _ _ _ _ _ _ _ _ _ U S V T Y D hD
  let W := D.symm.toLinearMap.comp (Y.comp T)
  let M := pencil U S V T Y
  have solve (y : B) : D (W y) = Y (T y) := D.apply_symm_apply _
  have transfer (x : P) (y : B) (hx : x + U (Y (V x + T y)) = 0) :
      Y (V x + T y) = W y := by
    apply D.injective
    rw [hD, solve]
    have hz := congrArg (fun t => Y (V t)) hx
    simp only [map_zero, map_add] at hz
    rw [map_add, add_right_comm]
    simp only [map_add]
    rw [hz, zero_add]
  have coordinates (xy : ↥(ker M)) :
      xy.val.1 = -U (W xy.val.2) ∧ S (W xy.val.2) = 0 := by
    have eq := mem_ker.mp xy.property
    have hx : xy.val.1 + U (Y (V xy.val.1 + T xy.val.2)) = 0 :=
      congrArg Prod.fst eq
    have hs : S (Y (V xy.val.1 + T xy.val.2)) = 0 := congrArg Prod.snd eq
    rw [transfer _ _ hx] at hs hx
    exact ⟨eq_neg_of_add_eq_zero_left hx, hs⟩
  have recover (y : ↥(ker (S.comp W))) :
      (-U (W y.val), y.val) ∈ ker M := by
    have hsy : S (W y.val) = 0 := mem_ker.mp y.property
    have hwy := solve y.val
    rw [hD] at hwy
    have hz : Y (V (-U (W y.val)) + T y.val) = W y.val := by
      rw [map_add, map_neg, map_neg, ← hwy, add_comm (W _), neg_add_cancel_left]
    rw [mem_ker]
    change (-U (W y.val) + U (Y (V (-U (W y.val)) + T y.val)),
        S (Y (V (-U (W y.val)) + T y.val))) = (0, 0)
    rw [hz, hsy, neg_add_cancel]
  let e : ↥(ker M) ≃ₗ[K] ↥(ker (S.comp W)) :=
    { toFun := fun xy => ⟨xy.val.2, mem_ker.mpr (coordinates xy).2⟩
      invFun := fun y => ⟨(-U (W y.val), y.val), recover y⟩
      left_inv := fun xy =>
        Subtype.ext (Prod.ext (coordinates xy).1.symm rfl)
      right_inv := fun y => Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  have hm := finrank_range_add_finrank_ker M
  have hs := finrank_range_add_finrank_ker (S.comp W)
  rw [Module.finrank_prod, e.finrank_eq] at hm
  change finrank K (range M) = finrank K P + finrank K (range (S.comp W))
  omega

theorem sparse_certificate : SparseCertificate := by
  intro K X W _ _ _ _ _ m H π R h b w base axis
    unique hw hb ha pb pa po rb ra
  have build (n : ℕ) : ∃ x : X, H x = h ∧ R x = b ∧
      ∀ i : Fin m, i.val < n → π i x = π i w := by
    induction n with
    | zero => exact ⟨base, hb, rb, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ n ih =>
      obtain ⟨x, hx, rx, hxπ⟩ := ih
      by_cases hn : n < m
      · let j : Fin m := ⟨n, hn⟩
        let c := (π j w - π j x) / π j (axis j)
        refine ⟨x + c • (axis j - base), ?_, ?_, ?_⟩
        · simp [hx, ha, hb]
        · simp [rx, ra, rb]
        intro i hi
        by_cases hij : i = j
        · subst i
          rw [map_add, map_smul, map_sub, pb, sub_zero, smul_eq_mul]
          dsimp [c]
          rw [div_mul_cancel₀ _ (pa j), add_sub_cancel]
        · have hne : i.val ≠ n := fun he => hij (Fin.ext he)
          have hlt : i.val < n := by omega
          simp [hxπ i hlt, po i j hij, pb]
      · exact ⟨x, hx, rx, fun i _ => hxπ i (by omega)⟩
  obtain ⟨x, hx, rx, hxπ⟩ := build m
  rw [← unique x w (hx.trans hw.symm) (fun i => hxπ i i.isLt)]
  exact rx

private theorem pivot_bound (a : ℕ) (ha : 0 < a) : a + 2 ≤ 3 ^ a := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases he : a = 0
    · subst a; decide
    rw [Nat.pow_succ]
    have h := ih (by omega)
    omega

private theorem grid_product (p : List ℕ) (hp : ∀ a ∈ p, 0 < a) :
    gridSize p ≤ 3 ^ p.sum := by
  induction p with
  | nil => simp [gridSize]
  | cons a p ih =>
    have ha := hp a (by simp)
    have ht := ih (fun x hx => hp x (by simp [hx]))
    rw [List.sum_cons, Nat.pow_add]
    exact Nat.mul_le_mul (pivot_bound a ha) ht

theorem grid_bound : GridBound := by
  intro p hp
  have h := grid_product p hp
  constructor
  · exact Nat.mul_le_mul_left 6 h
  intro a ha
  rw [Nat.pow_add, ← Nat.mul_assoc]
  exact Nat.mul_le_mul (by have := pivot_bound a ha; omega) h

theorem completeness : Completeness := by
  intro K X E J _ _ _ _ _ D L rows t w separate probes
  apply D.injective
  rw [D.apply_symm_apply]
  apply separate
  intro j
  obtain ⟨m,p,H,π,base,axis,uniq,hb,ha,pb,pa,po,rb,ra⟩ := probes j
  exact sparse_certificate m H π ((rows j).comp (D.toLinearMap.comp L))
    (H w) (rows j t) w base axis uniq rfl hb ha pb pa po rb ra

private theorem stable_subspace
    {K E : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (A : E →ₗ[K] E) (v : E) (U : Submodule K E)
    (hu : ∀ k : ℕ, k < finrank K E → (⇑A)^[k] v ∈ U) :
    ∃ P : Submodule K E, P ≤ U ∧ v ∈ P ∧ ∀ x ∈ P, A x ∈ P := by
  let seeds (i : ℕ) := {z : E | ∃ k : ℕ, k < i ∧ (⇑A)^[k] v = z}
  let P (i : ℕ) := Submodule.span K (seeds i)
  have mon (i : ℕ) : P i ≤ P (i+1) := by
    apply Submodule.span_mono
    rintro z ⟨k,hk,rfl⟩
    exact ⟨k, by omega, rfl⟩
  have stable : ∃ i ≤ finrank K E, P i = P (i+1) := by
    by_contra hf
    have grow (j : ℕ) (hj : j ≤ finrank K E + 1) : j ≤ finrank K (P j) := by
      induction j with
      | zero => omega
      | succ j ih =>
        have lt : P j < P (j+1) :=
          lt_of_le_of_ne (mon j) (fun he => hf ⟨j, by omega, he⟩)
        have hlt := Submodule.finrank_lt_finrank_of_lt lt
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) hlt)
    have := grow _ le_rfl
    have hmax := (P (finrank K E + 1)).finrank_le
    omega
  obtain ⟨i,hi,he⟩ := stable
  have base : v ∈ P i := by
    rw [he]
    exact Submodule.subset_span (s := seeds (i+1)) ⟨0, by omega, rfl⟩
  have inc : P i ≤ U := by
    apply Submodule.span_le.mpr
    rintro z ⟨k,hk,rfl⟩
    exact hu k (by omega)
  refine ⟨P i, inc, base, ?_⟩
  have mapped : (P i).map A ≤ P i := by
    apply (Submodule.map_span_le A (seeds i) (P i)).mpr
    rintro z ⟨k,hk,rfl⟩
    rw [he]
    exact Submodule.subset_span (s := seeds (i+1))
      ⟨k+1, by omega, Function.iterate_succ_apply' A k v⟩
  exact fun x hx => mapped (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)

theorem krylov_test : KrylovTest := by
  intro K E _ _ _ _ A v τ D U hD hu
  obtain ⟨P,inc,base,stable⟩ := stable_subspace A v U hu
  have mapped : P.map D.toLinearMap ≤ P := by
    rintro _ ⟨x,hx,rfl⟩
    rw [LinearEquiv.coe_coe, hD]
    exact P.sub_mem hx (P.smul_mem τ (stable x hx))
  have equal := Submodule.eq_of_le_of_finrank_eq mapped (D.finrank_map_eq P)
  have belongs : τ • v ∈ P.map D.toLinearMap := by
    rw [equal]
    exact P.smul_mem τ base
  obtain ⟨y,hy,hyv⟩ := Submodule.mem_map.mp belongs
  rw [← hyv, LinearEquiv.coe_coe, D.symm_apply_apply]
  exact inc hy

theorem projection_bound : ProjectionBound := by
  intro K V _ _ _ _ n ρ v U diag tri incl
  have surj : Function.Surjective ρ := by
    intro y
    have fill (m : ℕ) : ∃ x : V, ∀ i : Fin n, i.val < m → ρ x i = y i := by
      induction m with
      | zero => exact ⟨0, fun i hi => (Nat.not_lt_zero _ hi).elim⟩
      | succ m ih =>
        obtain ⟨x,hx⟩ := ih
        by_cases hm : m < n
        · let j : Fin n := ⟨m,hm⟩
          refine ⟨x + ((y j - ρ x j) / ρ (v j) j) • v j, ?_⟩
          intro i hi
          rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hij : i = j
          · subst i
            rw [div_mul_cancel₀ _ (diag j), add_sub_cancel]
          · have hne : i.val ≠ m := fun he => hij (Fin.ext he)
            have hlt : i.val < m := by omega
            rw [tri i j hlt, mul_zero, add_zero, hx i hlt]
        · exact ⟨x, fun i _ => hx i (by omega)⟩
    obtain ⟨x,hx⟩ := fill n
    exact ⟨x, funext fun i => hx i i.isLt⟩
  have r := finrank_range_add_finrank_ker ρ
  rw [range_eq_top.mpr surj, finrank_top, Module.finrank_pi, Fintype.card_fin] at r
  exact (Nat.add_le_add_left (Submodule.finrank_mono incl) n).trans r.le

theorem translation : Translation := by
  intro K E _ _ _ C Z Y D t f₀ f₁ hD h₀ h₁
  dsimp only
  have hp : t + C f₀ + C (D.symm (D (f₁ - f₀))) = t + C f₁ := by
    rw [D.symm_apply_apply, map_sub]
    abel
  refine ⟨?_, hp⟩
  rw [hp, hD, map_sub, map_sub]
  have step : f₁ - f₀ =
      (Z (t + C f₁) + Y (t + C f₁)) - Z (t + C f₀) := congrArg₂ (· - ·) h₁ h₀
  rw [step, map_add Z, map_add Z]
  abel

open MvPolynomial in
theorem determinant_grid : DeterminantGrid := by
  intro K ι σ _ _ _ _ M budget grid hm hg
  have hd (s : σ) : M.det.degreeOf s ≤ ∑ i, budget i s := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    apply (degreeOf_sum_le _ _ _).trans
    apply Finset.sup_le
    intro perm _
    have hprod : degreeOf s (∏ i, M.transpose (perm i) i) ≤ ∑ i, budget i s := by
      apply (degreeOf_prod_le _ _ _).trans
      exact Finset.sum_le_sum (fun i _ => hm i (perm i) s)
    rcases Int.units_eq_one_or (Equiv.Perm.sign perm) with plus|minus
    · simpa only [plus, Units.val_one, Int.cast_one, one_mul] using hprod
    · simp only [minus, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        neg_one_mul, degreeOf_neg]
      exact hprod
  refine ⟨hd, ?_⟩
  constructor
  · intro h x _
    rw [← RingHom.map_det, h, map_zero]
  · intro h
    apply eq_zero_of_eval_zero_at_prod_finset M.det grid
      (fun s => lt_of_le_of_lt (hd s) (hg s))
    intro x hx
    rw [RingHom.map_det]
    exact h x hx

theorem mulVec_inj {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι K) :
    (∀ w, M.mulVec w = 0 → w = 0) ↔ M.det ≠ 0 := by
  change (∀ w, M.mulVecLin w = 0 → w = 0) ↔ M.det ≠ 0
  rw [← LinearMap.ker_eq_bot', LinearMap.ker_eq_bot, Matrix.coe_mulVecLin,
    Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

theorem sample_singular {K E ι : Type} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι K) (j : ι) (L : (ι → K) →ₗ[K] E) (R : E →ₗ[K] (ι → K))
    (A : E →ₗ[K] E) (t : E) (hl : L (Pi.single j 1) = 0)
    (hM : ∀ u, M.mulVec u = R (L u - A (L u) - u j • t))
    (hu : ∀ k : ℕ, k < finrank K E → (⇑A)^[k] t ∈ range L) :
    M.det = 0 := by
  by_contra hd
  obtain ⟨P,inc,base,stable⟩ := stable_subspace A t (range L) hu
  let D : E →ₗ[K] E := LinearMap.id - A
  have relation (x : E) (hx : x ∈ P) (a : K) (he : D x = a • t) :
      x = 0 ∧ a = 0 := by
    obtain ⟨w,hw⟩ := mem_range.mp (inc hx)
    let u := w + (a - w j) • (Pi.single j 1 : ι → K)
    have lu : L u = x := by simp [u, hl, hw]
    have uj : u j = a := by simp [u]
    have hz : u = 0 := by
      apply (mulVec_inj M).mpr hd
      change x - A x = a • t at he
      rw [hM, lu, uj, he, sub_self, map_zero]
    rw [← lu, ← uj, hz]
    exact ⟨map_zero _, rfl⟩
  have invariant : ∀ x ∈ P, D x ∈ P := fun x hx => P.sub_mem hx (stable x hx)
  let d : P →ₗ[K] P := D.restrict invariant
  have inj : Function.Injective d := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hdx : D x.val = 0 := congrArg Subtype.val hx
    exact Subtype.ext (relation x.val x.property 0 (by rw [hdx, zero_smul])).1
  obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective inj ⟨t,base⟩
  have hdy : D y.val = t := congrArg Subtype.val hy
  exact one_ne_zero (relation y.val y.property 1 (by rw [hdy, one_smul])).2

theorem finite_probe : FiniteProbe := by
  intro K E ι σ _ _ _ _ _ _ _ M budget grid j L R A t B hm hg hl hb hu y w hw selected unique
  have hp : M.det = 0 := by
    apply (determinant_grid M budget grid hm hg).2.mpr
    intro x hx
    exact sample_singular (B x) j L R (A x) (t x) hl (hb x) (hu x hx)
  have hd : (B y).det = 0 := by
    unfold B
    rw [← RingHom.map_det, hp, map_zero]
  by_contra fail
  apply (mulVec_inj (B y)).mp _ hd
  intro v hv
  have hvw : v - v j • w = 0 := by
    apply unique
    · simp [hw]
    intro i hij
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hv]
    simp [selected i hij]
  have hvm : v = v j • w := sub_eq_zero.mp hvw
  have hh := congrFun hv j
  conv_lhs at hh => rw [hvm, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have hj : v j = 0 := (mul_eq_zero.mp hh).resolve_right fail
  rw [hvm, hj, zero_smul]

theorem passed_row {K E : Type} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] {n : ℕ} (last : Fin n) (D : E ≃ₗ[K] E)
    (L : (Fin n → K) →ₗ[K] E) (t : E) (row : E →ₗ[K] K) (w : Fin n → K)
    (hl : L (Pi.single last 1) = 0) (pass : Passed last D L t row w) :
    row (D (L w)) = row t := by
  obtain ⟨s,M,budget,grid,R,A,b,y,hm,hg,hb,hu,hw,hsel,hunique,hr,ha,ht⟩ := pass
  have out := finite_probe M budget grid last L R A b hm hg hl hb hu y w hw hsel hunique
  rw [hb,hr,hw,one_smul,map_sub,ha,ht] at out
  exact sub_eq_zero.mp out

theorem finite_trial : FiniteTrial := by
  intro K E J _ _ _ _ n last D L rows selected t w hl separate checked probes
  apply D.injective
  rw [D.apply_symm_apply]
  apply separate
  intro j
  by_cases hj : selected j
  · exact checked j hj
  obtain ⟨m,p,H,π,base,axis,uniq,hb,ha,pb,pa,po,cb,ca⟩ := probes j hj
  exact sparse_certificate m H π ((rows j).comp (D.toLinearMap.comp L))
    (H w) (rows j t) w base axis uniq rfl hb ha pb pa po
    (passed_row last D L t (rows j) base hl cb)
    (fun i => passed_row last D L t (rows j) (axis i) hl (ca i))

theorem regular_choice : RegularChoice := by
  intro K _ n m polys grid ne deg large
  let p := ∏ i, polys i
  have nonzero : p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => ne i)
  have bound : p.natDegree ≤ m * n := by
    apply (Polynomial.natDegree_prod_le Finset.univ polys).trans
    simpa using (Finset.sum_le_card_nsmul Finset.univ
      (fun i => (polys i).natDegree) n (fun i _ => deg i))
  by_contra missing
  apply nonzero
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
    (f := fun a : ↥grid => a.val) Subtype.val_injective
  · intro a
    unfold p
    rw [Polynomial.eval_prod]
    by_contra h
    exact missing ⟨a.val, a.property, fun i =>
      Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i)⟩
  · simpa using (lt_of_le_of_lt bound large)

theorem main : Claims :=
  ⟨rank_formula, projection_bound, sparse_certificate, completeness,
    determinant_grid, krylov_test, grid_bound, translation, finite_probe,
    finite_trial, regular_choice⟩
#print axioms Edmonds.main

end Edmonds
