import Statement
noncomputable section
open scoped Classical
open Fintype
namespace Anzis
variable {K : Type} [Field K] {k d p : ℕ} (w : E K k) (y : Tape K k)

theorem endmem (j : Fin k) : j ∈ ends k d ↔ k-d ≤ j.val := by simp [ends]

theorem endsize (hle : d ≤ k) : (ends k d).card = d := by
  unfold ends
  rw [← Fintype.card_subtype]
  conv_rhs => rw [← Fintype.card_fin d]
  apply card_congr
  refine {
    toFun := fun x => ⟨x.val.val - (k-d),by omega⟩
    invFun := fun i => ⟨⟨k-d+i.val,by omega⟩,by simp⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro x
    apply Subtype.ext
    apply Fin.ext
    exact Nat.add_sub_of_le x.property
  · intro x
    apply Fin.ext
    exact Nat.add_sub_cancel_left _ _

def origins (d p : ℕ) (w : E K k) (j : Fin k) : K :=
  if j.val < k-d then
    if p+1+j.val < k then 0 else if p+1+j.val = k then 1 else w j
  else 0

def shift (d p : ℕ) (w : E K k) : Aug K k →ₗ[K] Aug K k :=
  (LinearMap.pi (fun i : Fin k => if h : d ≤ i.val then
     col K (⟨i.val-d,by omega⟩ : Fin k) else 0)).prod
  (((Pi.basisFun K (Fin k)).constr K (origins d p w)).comp (LinearMap.fst K (E K k) K))

theorem shift_apply (v : Aug K k) (j : Fin k) :
    (shift d p w v).1 j =
    if h : d ≤ j.val then v.1 ⟨j.val-d,by omega⟩ else 0 := by
  simp [shift,LinearMap.pi_apply]
  split <;> rfl

theorem simple_shift (hd : 0 < d) : ¬Bad (domainOf K (ends k d)) (shift d p w) := by
  rintro ⟨S, ⟨x,hx,hne⟩, sub, st⟩
  have aux (n : ℕ) (j : Fin k) (hj : k-j.val ≤ n) : ∀ v ∈ S, v.1 j = 0 := by
    induction n generalizing j with
    | zero => omega
    | succ n ih =>
      intro v hv
      by_cases h : k-d ≤ j.val
      · exact (sub _ hv).2 j ((endmem _).mpr h)
      · let i : Fin k := ⟨j.val+d,by omega⟩
        have he := ih i (by unfold i; simp; omega) _ (st v hv)
        rw [shift_apply,dif_pos (show d ≤ i.val by simp [i])] at he
        simpa [i] using he
  exact hne (Prod.ext (funext fun j => aux k j (by omega) x hx) (sub _ hx).1)

def unit (K : Type) [Field K] (j : Fin k) : E K k := Pi.single j 1

theorem state_shift (j : Fin k) :
    state (shift d p w) (unit K j) =
      if h : j.val+d < k then unit K (⟨j.val+d,h⟩ : Fin k) else 0 := by
  funext i
  change (shift d p w (unit K j,0)).1 i = _
  rw [shift_apply]
  simp only [unit,Pi.single_apply, Pi.zero_apply]
  split_ifs <;> simp_all only [Pi.single_apply, Pi.zero_apply, Fin.ext_iff] <;> first | omega | (split_ifs <;> first | rfl | omega)

theorem out_shift (j : Fin k) : out (shift d p w) (unit K j) = origins d p w j := by
  change ((Pi.basisFun K (Fin k)).constr K (origins d p w)) (Pi.single j 1) = _
  rw [← Pi.basisFun_apply,Basis.constr_basis]

theorem pick {U : Type} [AddCommGroup U] [Module K U] (B : Finset (Fin k))
    (j : Fin k) (f : Fin k → U) :
    (∑ i ∈ B, unit K j i • f i) = if j ∈ B then f j else 0 := by
  simp [unit,Pi.single_apply,ite_smul]

theorem entry0 (j : Fin k) :
    row (shift d p w) (ends k d) y 0 (unit K j) =
      origins d p w j + if j ∈ ends k d then (y j).2 else 0 := by
  rw [row]
  change (filled (shift d p w) (ends k d) y (unit K j,0)).2 = _
  unfold filled
  rw [LinearMap.add_apply, LinearMap.sum_apply]
  simp only [LinearMap.smulRight_apply]
  change out (shift d p w) (unit K j) + (∑ i ∈ ends k d, unit K j i • y i).2 = _
  rw [out_shift, pick]
  split <;> rfl

theorem entryS (j : Fin k) {n : ℕ} (hn : n < k) :
    row (shift d p w) (ends k d) y (n+1) (unit K j) =
    if h : j.val+d < k then
      row (shift d p w) (ends k d) y n (unit K (⟨j.val+d,h⟩ : Fin k))
    else (y j).1 ⟨n,hn⟩ := by
  rw [row, LinearMap.add_apply, LinearMap.comp_apply, state_shift, LinearMap.sum_apply]
  simp only [LinearMap.smulRight_apply, dif_pos hn, LinearMap.proj_apply]
  simp only [pick,endmem]
  split_ifs <;> first | omega | simp

theorem terminal_stream (hd : 0 < d) (hp : d ≤ p) (j : Fin k) (hj : k-d ≤ j.val) (n : ℕ) :
    stream d p w y (d*n+j.val) =
    if n = 0 then (y j).2 else
      if hn : n-1 < k then (y j).1 ⟨n-1,hn⟩ else 0 := by
  have hlt : j.val-(k-d) < d := by omega
  have he : d*n+j.val-(k-d) = j.val-(k-d)+d*n := by omega
  unfold stream
  rw [if_neg (by omega),if_neg (by omega), dif_neg (by omega), he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt,
      Nat.add_sub_of_le hj, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hlt, zero_add]
  simp [j.isLt]

theorem entry (hd : 0 < d) (hp : d ≤ p) (n : ℕ) (hn : n < k) (j : Fin k) :
    row (shift d p w) (ends k d) y n (unit K j) = stream d p w y (d*n+j.val) := by
  induction n generalizing j with
  | zero =>
    simp only [entry0,endmem]
    by_cases h : k-d ≤ j.val
    · rw [terminal_stream w y hd hp j h]
      simp [origins,h,not_lt.mpr h]
    · simp [origins,stream,h,lt_of_not_ge h]
  | succ n ih =>
    have h0 := Nat.lt_of_succ_lt hn
    rw [entryS _ _ j h0]
    split
    · rw [ih h0]
      simp [Nat.mul_succ, add_comm, add_assoc, add_left_comm]
    · rw [terminal_stream w y hd hp j (by omega)]
      simp [h0]
end Anzis
