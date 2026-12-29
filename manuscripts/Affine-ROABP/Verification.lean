import Statement

namespace Orbits
open MvPolynomial Matrix

theorem selectForms : Selection := by
  intro E fin dec n count good L R init step
  suffices aux : ∀ k ≤ n, ∃ S, good S ∧ S.card = k from aux n le_rfl
  intro k
  induction k with
  | zero => exact fun _ => ⟨∅, init, rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨S, h, hs⟩ := ih (by omega)
    obtain ⟨a,b,c,d,e⟩ := step S h (by omega)
    have inter := Finset.card_le_card (Finset.subset_inter a b)
    have un := Finset.card_union_add_card_inter (L S) (R S)
    have lt : (L S ∪ R S).card < Fintype.card E := by omega
    obtain ⟨x, hx⟩ : ∃ x, x ∉ L S ∪ R S := by
      by_contra! hh
      exact (Finset.card_lt_iff_ne_univ _).mp lt (Finset.eq_univ_of_forall hh)
    have xl : x ∉ L S := fun h' => hx (Finset.mem_union_left _ h')
    have xr : x ∉ R S := fun h' => hx (Finset.mem_union_right _ h')
    exact ⟨insert x S, e x xl xr, by rw [Finset.card_insert_of_not_mem (fun hx => xl (a hx)), hs]⟩

private theorem sizeBound {D I J : Type} [CommRing D] [IsDomain D]
    [DecidableEq I] [Fintype I] [Fintype J] (L : Matrix I J D) (R : Matrix J I D)
    (d : I → D) (ne : ∀ i, d i ≠ 0) (eq : L * R = diagonal d) :
    Fintype.card I ≤ Fintype.card J := by
  let f := algebraMap D (FractionRing D)
  have h : IsUnit ((L.map f) * (R.map f)) := by
    rw [← Matrix.map_mul, eq, isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      Matrix.det_diagonal, isUnit_iff_ne_zero]
    have hn : (∏ i, d i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => ne i
    simpa using (IsFractionRing.injective D (FractionRing D)).ne hn
  rw [← rank_of_isUnit _ h]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

variable {n : ℕ}
private def substIx (a b : Words n) : V n → (Fin n × Bool) :=
  Sum.elim (fun i => (i, a i)) (fun i => (i, !(b i)))

private theorem injDiag (a : Words n) : Function.Injective (substIx a a) := by
  rintro (i | i) (j | j) <;> simp [substIx] <;> intro h <;> subst j <;> simp

private theorem zeroOff {K : Type} [Field K] (g : MvPolynomial (V n) K)
    (h : matched K n ∣ g) (a b : Words n) (hab : a ≠ b) :
    rename (substIx a b) g = 0 := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ b i := by
    by_contra! h'
    exact hab (funext h')
  have bit : a i = !(b i) := by cases e : b i <;> simp_all
  rw [map_mul, matched, map_prod, Finset.prod_eq_zero (Finset.mem_univ i), zero_mul]
  simp [substIx, bit]

theorem cutWidth : CutBound := by
  intro K field n w g hg div sep
  obtain ⟨L,R,he⟩ := sep
  let D := MvPolynomial (Fin n × Bool) K
  let A : Matrix (Words n) (Fin w) D :=
    Matrix.of fun a j => rename (fun i => (i, a i)) (L j)
  let B : Matrix (Fin w) (Words n) D :=
    Matrix.of fun j b => rename (fun i => (i, !(b i))) (R j)
  let d : Words n → D := fun a => rename (substIx a a) g
  have hn : ∀ a, d a ≠ 0 := by
    intro a
    simpa [d] using (rename_injective (substIx a a) (injDiag a)).ne hg
  have heval : ∀ a b, (A * B) a b = rename (substIx a b) g := by
    intro a b
    rw [he, map_sum, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, rename_rename, rename_rename]
    rfl
  have hd : A * B = diagonal d := by
    ext a b : 1
    rw [heval, diagonal_apply]
    split
    · next h => subst b; rfl
    · next h => exact zeroOff g div a b h
  simpa [Words, Fintype.card_fun] using sizeBound A B d hn hd

section Transport
variable {K : Type} [Field K]

private noncomputable def joint (A B : CoordAut K n) :
    MvPolynomial (V n) K →ₐ[K] MvPolynomial (V n) K :=
  aeval (Sum.elim
    (fun i => rename (Sum.inl : Fin n → V n) (A (X i)))
    (fun i => rename (Sum.inr : Fin n → V n) (B (X i))))

private theorem joint_inl (A B : CoordAut K n) (q : MvPolynomial (Fin n) K) :
    joint A B (rename Sum.inl q) = rename Sum.inl (A q) := by
  have e : (joint A B).comp (rename Sum.inl) =
      (rename (Sum.inl : Fin n → V n)).comp A.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [joint]
  exact DFunLike.congr_fun e q

private theorem joint_inr (A B : CoordAut K n) (q : MvPolynomial (Fin n) K) :
    joint A B (rename Sum.inr q) = rename Sum.inr (B q) := by
  have e : (joint A B).comp (rename Sum.inr) =
      (rename (Sum.inr : Fin n → V n)).comp B.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [joint]
  exact DFunLike.congr_fun e q

private theorem joint_leftInverse (A B : CoordAut K n) :
    Function.LeftInverse (joint A B) (joint A.symm B.symm) := by
  have e : (joint A B).comp (joint A.symm B.symm) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    rintro (i | i)
    · rw [AlgHom.comp_apply, ← rename_X (Sum.inl : Fin n → V n),
        joint_inl, joint_inl, AlgEquiv.apply_symm_apply]
      rfl
    · rw [AlgHom.comp_apply, ← rename_X (Sum.inr : Fin n → V n),
        joint_inr, joint_inr, AlgEquiv.apply_symm_apply]
      rfl
  exact fun p => DFunLike.congr_fun e p

theorem transportWidth : TransportBound := by
  intro K field n w A B g hg dv sep
  let T := joint A.symm B.symm
  have hn : T g ≠ 0 := by
    rw [← map_zero T]
    exact (joint_leftInverse A B).injective.ne hg
  have hprod : T (transformed A B) = matched K n := by
    simp only [T, transformed, matched, map_prod, map_sub, joint_inl, joint_inr,
      AlgEquiv.symm_apply_apply, rename_X]
  apply cutWidth K n w (T g) hn
  · rw [← hprod]
    exact map_dvd T dv
  · obtain ⟨L,R,h⟩ := sep
    refine ⟨fun j => A.symm (L j), fun j => B.symm (R j), ?_⟩
    rw [h, map_sum]
    simp only [T, map_mul, joint_inl, joint_inr]

end Transport

section Projections
open Submodule Module
variable {K M W E : Type} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup W] [Module K W]

private theorem span_card (f : E → M) (S : Finset E) (h : LinearIndepOn K f (S : Set E)) :
    finrank K (span K (f '' (S : Set E))) = S.card := by
  rw [Set.image_eq_range, finrank_span_eq_card h]
  exact Fintype.card_coe S

variable [FiniteDimensional K M] [FiniteDimensional K W]

private theorem comap_dim (P : M →ₗ[K] W) (T : Submodule K W) :
    finrank K (comap P T) ≤ finrank K T + finrank K (LinearMap.ker P) := by
  let U := comap P T
  let r := P.comp U.subtype
  have hr : LinearMap.range r ≤ T := by
    rintro _ ⟨x,rfl⟩
    exact x.property
  let s := U.subtype.comp (LinearMap.ker r).subtype
  have hs : LinearMap.range s ≤ LinearMap.ker P := by
    rintro _ ⟨x,rfl⟩
    exact x.property
  have hi : Function.Injective s := U.subtype_injective.comp (LinearMap.ker r).subtype_injective
  have hk := finrank_mono hs
  rw [LinearMap.finrank_range_of_inj hi] at hk
  change finrank K U ≤ _
  rw [← r.finrank_range_add_finrank_ker]
  exact Nat.add_le_add (finrank_mono hr) hk

variable [Fintype E]

private noncomputable def blocked (K : Type) [Field K] [Module K W] (v : E → W)
    (S : Finset E) : Finset E := by
  classical
  exact Finset.univ.filter (fun x => v x ∈ span K (v '' (S : Set E)))

omit [FiniteDimensional K W] in
private theorem blocked_iff (v : E → W) (S : Finset E) (x : E) :
    x ∈ blocked K v S ↔ v x ∈ span K (v '' (S : Set E)) := by
  classical
  simp [blocked]

omit [FiniteDimensional K W] in
private theorem blocked_sub (v : E → W) (S : Finset E) : S ⊆ blocked K v S := by
  intro x hx
  exact (blocked_iff v S x).mpr (subset_span (Set.mem_image_of_mem _ hx))

private theorem blocked_bound (f : E → M) (P : M →ₗ[K] W)
    (count : 3*n ≤ Fintype.card E)
    (spark : ∀ S : Finset E, S.card = 2*n → LinearIndepOn K f (S : Set E))
    (hP : finrank K (LinearMap.ker P) ≤ n)
    (S : Finset E) (ind : LinearIndepOn K (P ∘ f) (S : Set E)) (hs : S.card < n) :
    (blocked K (P ∘ f) S).card ≤ n + S.card := by
  by_contra! h
  obtain ⟨T,hT,ht⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt h)
  obtain ⟨U,hU,_,hu⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ T)
    (show T.card ≤ 2*n by omega) (by rw [Finset.card_univ]; omega)
  have hi : LinearIndepOn K f (T : Set E) := (spark U hu).mono (Finset.coe_subset.mpr hU)
  let D := span K ((P ∘ f) '' (S : Set E))
  have hd : span K (f '' (T : Set E)) ≤ comap P D := by
    apply span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact (blocked_iff (P ∘ f) S x).mp (hT hx)
  have hb := (finrank_mono hd).trans (comap_dim P D)
  rw [span_card f T hi, show finrank K D = S.card from span_card _ _ ind] at hb
  omega

theorem selectProjections : ProjectedSelection := by
  intro K field M W m₁ m₂ m₃ w₁ w₂ w₃ E fin n f P Q count spark hP hQ
  classical
  let good := fun S : Finset E =>
    LinearIndepOn K (P ∘ f) (S : Set E) ∧ LinearIndepOn K (Q ∘ f) (S : Set E)
  have init : good ∅ := by
    simp only [good, Finset.coe_empty]
    exact ⟨linearIndepOn_empty K _, linearIndepOn_empty K _⟩
  have aux := selectForms E n count good (blocked K (P ∘ f)) (blocked K (Q ∘ f)) init
  suffices ∃ S, good S ∧ S.card = n by
    obtain ⟨S,h,hc⟩ := this
    exact ⟨S,hc,h⟩
  apply aux
  intro S h hs
  refine ⟨blocked_sub _ _, blocked_sub _ _, blocked_bound f P count spark hP S h.1 hs,
    blocked_bound f Q count spark hQ S h.2 hs, ?_⟩
  intro x hl hr
  have hx : x ∉ (S : Set E) := fun hh => hl (blocked_sub (P ∘ f) S hh)
  simp only [good, Finset.coe_insert, linearIndepOn_insert hx]
  exact ⟨⟨h.1, mt (blocked_iff (P ∘ f) S x).mpr hl⟩,
    ⟨h.2, mt (blocked_iff (Q ∘ f) S x).mpr hr⟩⟩

end Projections

theorem main : OrbitLemmas := ⟨selectForms, cutWidth, transportWidth, selectProjections⟩
#print axioms main
end Orbits
