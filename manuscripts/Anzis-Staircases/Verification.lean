import Grid
import Match
import Stair
noncomputable section
open scoped Classical
open Fintype
namespace Anzis
variable {K : Type} [Field K] {k d p : ℕ}

def tailSymbol (d : ℕ) (y : Tape K k) (l : ℕ) : K :=
  let j := k-d + l % d
  let n := l/d
  if hj : j < k then
    if n = 0 then (y ⟨j,hj⟩).2
    else if hn : n-1 < k then (y ⟨j,hj⟩).1 ⟨n-1,hn⟩ else 0
  else 0

def assemble (k d p : ℕ) (x : Symbols K k d p × Tape K k) : Symbols K k d p :=
  fun i => if i.val < p-d then x.1 i else tailSymbol d x.2 (i.val-(p-d))

def early (k d p : ℕ) (w : Symbols K k d p) : E K k :=
  fun j => if h : p + 1 + j.val - k - 1 < p+d*(k-1) then
    w ⟨p + 1 + j.val - k - 1,h⟩ else 0

theorem assemble_add (x y : Symbols K k d p × Tape K k) :
    assemble k d p (x+y) = assemble k d p x + assemble k d p y := by
  funext i
  simp only [assemble,tailSymbol,Prod.fst_add,Prod.snd_add,Pi.add_apply]
  split_ifs <;> simp

theorem assemble_surj (hd : 0 < d) (hle : d ≤ k) (hp : d ≤ p) :
    Function.Surjective (assemble (K := K) k d p) := by
  intro z
  let readAt (a : ℕ) := if h : a < p+d*(k-1) then z ⟨a,h⟩ else 0
  let idx (j : Fin k) (n : ℕ) := (p-d)+(j.val-(k-d))+d*n
  let y : Tape K k := fun j => (fun i => readAt (idx j (i.val+1)),readAt (idx j 0))
  refine ⟨(z,y), ?_⟩
  funext i
  unfold assemble
  split
  · rfl
  · rename_i hi
    let l := i.val-(p-d)
    let j : Fin k := ⟨k-d+l%d, by have := Nat.mod_lt l hd; omega⟩
    have hl : l < k*d := by
      have hd' : k*d = d*(k-1)+d := by
        rw [Nat.mul_comm,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ k)]
      unfold l
      omega
    have hn : l/d < k := (Nat.div_lt_iff_lt_mul hd).mpr hl
    have hh : readAt (idx j (l/d)) = z i := by
      have eq : idx j (l/d) = i.val := by
        unfold idx j
        dsimp
        rw [Nat.add_sub_cancel_left, Nat.add_assoc, Nat.mod_add_div]
        unfold l
        omega
      rw [eq]
      simp [readAt,i.isLt]
    change tailSymbol d y l = _
    unfold tailSymbol
    dsimp only
    rw [dif_pos (show k-d+l%d < k from j.isLt)]
    by_cases hv : l/d = 0
    · rw [if_pos hv]
      rw [hv] at hh
      exact hh
    · rw [if_neg hv, dif_pos (by omega : l/d-1 < k)]
      change readAt (idx j (l/d-1+1)) = _
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hv)]
      exact hh

theorem as_matrix (w : Symbols K k d p) (y : Tape K k) (hd : 0 < d) (hle : d ≤ k) (hp : d ≤ p) :
    jacobi k d p (assemble k d p (w,y)) = stair d p (early k d p w) y := by
  ext i j
  have bound : p+1+(d*i.val+j.val)-k-1 < p+d*(k-1) := by
    have hh := Nat.mul_le_mul_left d (show i.val ≤ k-1 by omega)
    omega
  unfold jacobi stair stream
  dsimp only
  rw [dif_pos bound]
  split
  · rfl
  split
  · rfl
  rename_i hn he
  simp only [assemble]
  split
  · rename_i h
    rw [dif_pos (by omega : d*i.val+j.val < k-d)]
    simp [early,bound]
  · rename_i h
    rw [dif_neg (by omega : ¬d*i.val+j.val < k-d)]
    have eq : p+1+(d*i.val+j.val)-k-1-(p-d) = d*i.val+j.val-(k-d) := by omega
    rw [eq]
    rfl

theorem uniform_sum {L M : Type} [AddCommGroup L] [AddCommGroup M]
    [Fintype L] [Fintype M] (f : L → M) (add : ∀ x y, f (x+y) = f x + f y)
    (surj : Function.Surjective f) (g : M → ℕ) :
    card M * (∑ x, g (f x)) = card L * (∑ y, g y) := by
  have eq (z : M) : ∑ x, g (f x + z) = ∑ x, g (f x) := by
    obtain ⟨v,rfl⟩ := surj z
    simpa only [Equiv.coe_addRight,Function.comp_apply,add] using
      (Equiv.sum_comp (Equiv.addRight v) (g ∘ f))
  have aux (x : L) : ∑ z, g (f x+z) = ∑ y, g y :=
    Equiv.sum_comp (Equiv.addLeft (f x)) g
  calc
    _ = ∑ z : M, ∑ x, g (f x + z) := by simp [eq]
    _ = ∑ x, ∑ z : M, g (f x + z) := Finset.sum_comm
    _ = _ := by simp [aux]
end Anzis
end

noncomputable section
open scoped Classical
open Fintype
namespace Anzis

theorem generalized (K : Type) [Field K] [Fintype K] : HankelLaw K := by
  intro k T B hs
  rw [matching]
  exact count_formula T B hs

#print axioms generalized

theorem matrix_rep {K : Type} [Field K] {k d p : ℕ} (w : E K k) (y : Tape K k)
    (hd : 0 < d) (hp : d ≤ p) :
    (stair d p w y).mulVecLin = hankel (shift d p w) (ends k d) y := by
  apply (Pi.basisFun K (Fin k)).ext
  intro j
  rw [Pi.basisFun_apply,Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
  funext i
  exact (entry w y hd hp i.val i.isLt j).symm

theorem conditional (K : Type) [Field K] [Fintype K] : StaircaseLaw K := by
  intro k d p hd hle hp w
  have h := generalized K k (shift d p w) (ends k d) (simple_shift _ hd)
  have pointwise (y : Tape K k) : (stair d p w y).det ≠ 0 ↔
      Function.Injective (hankel (shift d p w) (ends k d) y) := by
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
        ← Matrix.mulVec_injective_iff_isUnit, ← Matrix.coe_mulVecLin,matrix_rep _ _ hd hp]
  have dim : card (Aug K k) = card K ^ (k+1) := by
    rw [card_prod,card_fun,card_fin,pow_succ]
  rw [endsize hle,dim] at h
  simp_rw [card_subtype,pointwise]
  rw [card_subtype] at h
  exact h

#print axioms conditional

/-- Remove all auxiliary coordinates and count the ordinary symbol lists. -/
theorem main (K : Type) [Field K] [Fintype K] : JacobiLaw K := by
  intro k d p hd hle hp
  let M := Symbols K k d p
  let Y := Tape K k
  let g : M → ℕ := fun z => if (jacobi k d p z).det ≠ 0 then 1 else 0
  let D := (card K ^ (k+1)) ^ d
  let prod := ∏ i ∈ Finset.range d, (card K ^ (k+1) - card K ^ (k-i))
  have eq := uniform_sum (assemble (K := K) k d p) assemble_add
    (assemble_surj hd hle hp) g
  rw [Fintype.sum_prod_type,card_prod, mul_assoc] at eq
  have ee := Nat.eq_of_mul_eq_mul_left (card_pos (α := M)) eq
  have hh (w : M) : (∑ y : Y, g (assemble k d p (w,y))) * D = card Y * prod := by
    have aux := conditional K k d p hd hle hp (early k d p w)
    simp only [g,as_matrix w _ hd hle hp]
    rw [sum_card]
    exact aux
  have hsum : (∑ z : M, g z) * D = card M * prod := by
    apply Nat.eq_of_mul_eq_mul_left (card_pos (α := Y))
    rw [← mul_assoc,← ee,Finset.sum_mul]
    calc
      _ = ∑ _i : M, card Y * prod := Finset.sum_congr rfl (fun i _ => hh i)
      _ = _ := by simp [mul_left_comm]
  unfold g at hsum
  rw [sum_card] at hsum
  have hM : card M = card K ^ (p+d*(k-1)) := by rw [card_fun,card_fin]
  rw [hM] at hsum
  exact hsum

#print axioms main

/-- Adjoining the remaining factors can only decrease the benchmark. -/
theorem bound (K : Type) [Field K] [Fintype K] : AnzisBound K := by
  intro k d p hd hle hp
  let C := card {h : Symbols K k d p // (jacobi k d p h).det ≠ 0}
  let Q := card K ^ (k+1)
  let N := card K ^ (p+d*(k-1))
  have le (r : ℕ) (hr : d ≤ r) :
      N * (∏ i ∈ Finset.range r, (Q - card K ^ (k-i))) ≤ C * Q ^ r := by
    induction r, hr using Nat.le_induction with
    | base => exact le_of_eq (main K k d p hd hle hp).symm
    | succ r hr ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, pow_succ, ← mul_assoc]
      exact Nat.mul_le_mul ih (Nat.sub_le _ _)
  exact le k hle

#print axioms bound
end Anzis
