import JointOddLast

/-!
# Exact payoff at the last odd row

Only the first three entries of the kernel vector can see the three new
digits. The first test makes the third entry zero if the first two vanish.
-/

noncomputable section
namespace Anzis.Joint
open Matrix Finset
open scoped Classical
variable {K : Type*} [Field K] (s : ℕ) (x : Fin (4*s-1) → K)

private theorem last_digit (_hs : 1 ≤ s) (y : Fin 3 → K) (j : Fin (2*s+1)) :
    windows (2*s+1) 2 (Fin.append x y) (Fin.last (2*s)) j =
      tape (Fin.append x y) (4*s+2-j.val) := by
  have e : pairStart (Fin.last (2*s)).val + 2 = 4*s+2 := by
    simp only [Fin.val_last,pairStart]
    omega
  simp only [windows, of_apply, e, if_pos (show j.val ≤ 4*s+2 by omega)]

private theorem last_digit_diff (hs : 1 ≤ s) (y : Fin 3 → K) (j : Fin (2*s+1)) :
    tape (Fin.append x y) (4*s+2-j.val) -
    tape (Fin.append x (0 : Fin 3 → K)) (4*s+2-j.val) =
      (if j = ⟨2,by omega⟩ then y 0 else 0) +
      (if j = ⟨1,by omega⟩ then y 1 else 0) +
      (if j = ⟨0,by omega⟩ then y 2 else 0) := by
  have hpos : 4*s+2-j.val ≠ 0 := by omega
  have hlt : 4*s+2-j.val-1 < 4*s-1+3 := by omega
  rw [tape,tape, if_neg hpos, if_neg hpos, dif_pos hlt, dif_pos hlt]
  by_cases hj : j.val < 3
  · let i : Fin 3 := ⟨2-j.val,by omega⟩
    have eq : (⟨4*s+2-j.val-1,hlt⟩ : Fin (4*s-1+3)) = Fin.natAdd (4*s-1) i := by
      apply Fin.ext
      change 4*s+2-j.val-1 = (4*s-1)+(2-j.val)
      omega
    rw [eq, Fin.append_right, Fin.append_right, Pi.zero_apply, sub_zero]
    rcases (show j.val = 0 ∨ j.val = 1 ∨ j.val = 2 by omega) with e|e|e <;>
      simp only [Fin.ext_iff, i, e] <;> norm_num
    rfl
  · let i : Fin (4*s-1) := ⟨4*s+2-j.val-1,by omega⟩
    have eq : (⟨4*s+2-j.val-1,hlt⟩ : Fin (4*s-1+3)) = i.castAdd 3 := rfl
    rw [eq, Fin.append_left, Fin.append_left, sub_self]
    simp only [Fin.ext_iff]
    split_ifs <;> first | omega | simp

theorem odd_last_affine (hs : 1 ≤ s) (y : Fin 3 → K) (v : Fin (2*s+1) → K) :
    oddLastTest s x y v =
      v ⟨2,by omega⟩ * y 0 + v ⟨1,by omega⟩ * y 1 + v ⟨0,by omega⟩ * y 2 +
      oddLastTest s x 0 v := by
  rw [← sub_eq_iff_eq_add]
  have formula (z : Fin 3 → K) :
      oddLastTest s x z v = ∑ j, tape (Fin.append x z) (4*s+2-j.val) * v j := by
    change (∑ j, windows (2*s+1) 2 (Fin.append x z) (Fin.last (2*s)) j * v j) = _
    simp_rw [last_digit s x hs]
  rw [formula,formula,← sum_sub_distrib]
  simp only [← sub_mul,last_digit_diff s x hs,add_mul,ite_mul,zero_mul,sum_add_distrib,
    sum_ite_eq',mem_univ,if_true]
  ring

end Anzis.Joint
