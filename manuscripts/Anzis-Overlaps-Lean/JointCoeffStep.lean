import JointCoeffTape

/-!
# Conditional coefficients on original finite inputs

We fix the lower normalized digits. The divisor and higher coefficients
can remain arbitrary. Each admissible discrepancy matrix at s has the
same number of original inputs.
-/

noncomputable section
namespace Anzis.Joint
open PowerSeries Matrix

variable {K : Type*} {r : ℕ}

/-- Prefix, the newly read triple and the unused suffix. -/
def splitLists (s : Fin r) (x : ResidueLists K r) :
    ResidueLists K s.val × (K × K × K) × ResidueLists K (r-s.val-1) :=
  let lo : Fin s.val → Fin r := fun i => ⟨i.val,by omega⟩
  let hi : Fin (r-s.val-1) → Fin r := fun i => ⟨i.val+s.val+1,by omega⟩
  ((x.1 ∘ lo,x.2.1 ∘ lo,x.2.2 ∘ lo), (x.1 s,x.2.1 s,x.2.2 s),
    (x.1 ∘ hi,x.2.1 ∘ hi,x.2.2 ∘ hi))

private theorem piece_inj (s : Fin r) (f g : Fin r → K)
    (h₁ : (fun i : Fin s.val => f ⟨i.val,by omega⟩) = fun i => g ⟨i.val,by omega⟩)
    (h₂ : f s = g s)
    (h₃ : (fun i : Fin (r-s.val-1) => f ⟨i.val+s.val+1,by omega⟩) =
      fun i => g ⟨i.val+s.val+1,by omega⟩) : f = g := by
  funext i
  rcases lt_trichotomy i.val s.val with h|h|h
  · exact congrFun h₁ ⟨i.val,h⟩
  · rw [Fin.ext h,h₂]
  · have e := congrFun h₃ ⟨i.val-s.val-1,by omega⟩
    dsimp at e
    have he : (⟨i.val-s.val-1+s.val+1,by omega⟩ : Fin r) = i := Fin.ext (by dsimp; omega)
    rwa [he] at e

theorem splitLists_inj (s : Fin r) : Function.Injective (splitLists (K := K) s) := by
  intro x y e
  simp only [splitLists, Prod.mk.injEq] at e
  exact Prod.ext (piece_inj s _ _ e.1.1 e.2.1.1 e.2.2.1)
    (Prod.ext (piece_inj s _ _ e.1.2.1 e.2.1.2.1 e.2.2.2.1)
      (piece_inj s _ _ e.1.2.2 e.2.1.2.2 e.2.2.2.2))

variable [Field K]

theorem jetSeries_change (s : Fin r) (x : Fin r → K) (p : Fin s.val → K)
    (h : (fun i : Fin s.val => x ⟨i.val,by omega⟩) = p) :
    ∃ A : PowerSeries K, jetSeries x = jetSeries p + X^s.val*A ∧ constantCoeff K A = x s := by
  have hd : (X : PowerSeries K)^s.val ∣ jetSeries x - jetSeries p := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    have hi' : i < r := by omega
    rw [map_sub, sub_eq_zero]
    simp only [jetSeries, coeff_mk, dif_pos hi, dif_pos hi']
    exact congrFun h ⟨i,hi⟩
  obtain ⟨A,e⟩ := hd
  refine ⟨A,sub_eq_iff_eq_add'.mp e,?_⟩
  have eq := congrArg (coeff K s.val) e
  rw [map_sub,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,coeff_zero_eq_constantCoeff] at eq
  simpa [jetSeries,coeff_mk,s.isLt] using eq.symm

/-- The discrepancy coordinate of a normalized block. -/
def jetZ (x : ResidueLists K r) (s : ℕ) (D : Matrix (Fin 2) (Fin 2) K) :=
  graphU (jetSeries x.1) (jetSeries x.2.1) (jetSeries x.2.2) s + D

theorem jetZ_current (s : Fin r) (hs : 0 < s.val) (x : ResidueLists K r)
    (p : ResidueLists K s.val) (h : (splitLists s x).1 = p)
    (D : Matrix (Fin 2) (Fin 2) K) :
    jetZ x s.val D = graphDraw (jetSeries p.1) (jetSeries p.2.1)
      (jetSeries p.2.2) s.val D (splitLists s x).2.1 := by
  obtain ⟨A,hA,eA⟩ := jetSeries_change s x.1 p.1 (congrArg Prod.fst h)
  obtain ⟨B,hB,eB⟩ := jetSeries_change s x.2.1 p.2.1
    (congrArg (fun q => q.2.1) h)
  obtain ⟨C',hC,eC⟩ := jetSeries_change s x.2.2 p.2.2
    (congrArg (fun q => q.2.2) h)
  rw [jetZ,hA,hB,hC,graphU_change _ _ _ _ _ _ _ hs,graphDraw_eq _ _ _ _ hs,
    eA,eB,eC,add_right_comm]
  rfl

variable [Fintype K]

abbrev UnreadData (K : Type*) (r s : ℕ) := (Fin (r-1) → K) × ResidueLists K (r-s-1)

def tapeStep (s : Fin r) (x : Fin (4*r-1) → K) :
    ResidueLists K s.val × (K × K × K) × UnreadData K r s.val :=
  let e := normalizedTapeEquiv K r x
  let u := splitLists s e.2
  (u.1,u.2.1,e.1,u.2.2)

theorem tapeStep_bijective (s : Fin r) : Function.Bijective (tapeStep (K := K) s) := by
  classical
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro x y h
    simp only [tapeStep,Prod.mk.injEq] at h
    apply (normalizedTapeEquiv K r).injective
    exact Prod.ext h.2.2.1 (splitLists_inj s (Prod.ext h.1 (Prod.ext h.2.1 h.2.2.2)))
  · simp only [ResidueLists, UnreadData, Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    rw [show 4*r-1 = (s.val+(s.val+s.val)) +
      (3+((r-1)+(r-s.val-1+((r-s.val-1)+(r-s.val-1))))) by omega]
    simp only [pow_add,pow_succ,pow_zero,one_mul,mul_assoc]


private theorem fixed_pair_count {α β γ δ : Type*} (e : α ≃ β × γ × δ) (b : β) (c : γ) :
    Nat.card {x : α // (e x).1 = b ∧ (e x).2.1 = c} = Nat.card δ := by
  let j : {x : α // (e x).1 = b ∧ (e x).2.1 = c} ≃ δ := {
    toFun := fun x => (e x.val).2.2
    invFun := fun d => ⟨e.symm (b,c,d), by simp⟩
    left_inv := by
      rintro ⟨x,hx,hy⟩
      apply Subtype.ext
      change e.symm (b,c,(e x).2.2) = x
      rw [← hx,← hy]
      exact e.symm_apply_apply x
    right_inv := fun _ => by simp }
  exact Nat.card_congr j

/-- Every possible matrix with the prescribed trace has precisely
q^(r-1+3(r-s-1)) original inputs above a fixed normalized prefix. -/
theorem tapeStep_count (s : Fin r) (hs : 0 < s.val) (p : ResidueLists K s.val)
    (D Z : Matrix (Fin 2) (Fin 2) K) (hZ : trace Z = trace (jetZ p s.val D)) :
    Nat.card {x : Fin (4*r-1) → K // (tapeStep s x).1 = p ∧
      jetZ (normalizedTapeEquiv K r x).2 s.val D = Z} =
      (Fintype.card K)^(r-1+3*(r-s.val-1)) := by
  let e := Equiv.ofBijective _ (tapeStep_bijective (K := K) s)
  let j := graphDrawEquiv (jetSeries p.1) (jetSeries p.2.1) (jetSeries p.2.2) s.val hs D
  let z : {M : Matrix (Fin 2) (Fin 2) K // trace M = trace (jetZ p s.val D)} := ⟨Z,hZ⟩
  have rest : Nat.card (UnreadData K r s.val) = (Fintype.card K)^(r-1+3*(r-s.val-1)) := by
    classical
    simp only [Nat.card_eq_fintype_card,UnreadData,ResidueLists,Fintype.card_prod,
      Fintype.card_fun,Fintype.card_fin, ← pow_add]
    congr 1
    omega
  rw [← rest,← fixed_pair_count e p (j.symm z)]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => and_congr_right fun hp => ?_)
  rw [jetZ_current s hs _ p hp D]
  change (j (e x).2.1).val = z.val ↔ (e x).2.1 = j.symm z
  rw [Subtype.val_inj,Equiv.eq_symm_apply]

end Anzis.Joint
