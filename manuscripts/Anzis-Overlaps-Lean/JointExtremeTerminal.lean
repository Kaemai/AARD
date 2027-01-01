import JointExtremeTail
import JointTerminalDegrees
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Terminal states of the actual paired tests

The canonical degrees come from the original tape. Sorting them connects
the exact dimension profile with the even and odd terminal conditions.
-/

noncomputable section
namespace Anzis.Joint
open Matrix Finset
variable {K : Type*} [Field K] (s : ℕ) (x : Fin (4*s-1) → K)

/-- The canonical centered degrees in increasing order. -/
def sortedDegree : Fin 4 → ℤ := centeredDegree s x ∘ Tuple.sort (centeredDegree s x)

theorem sortedDegree_residue (a b : Fin 4) (h : a ≠ b) :
    sortedDegree s x a % 4 ≠ sortedDegree s x b % 4 := by
  let e := Tuple.sort (centeredDegree s x)
  have h₁ := leastDegree_mod s x (e a)
  have h₂ := leastDegree_mod s x (e b)
  have ne : (e a).val ≠ (e b).val := fun H => h (e.injective (Fin.ext H))
  change centeredDegree s x (e a) % 4 ≠ centeredDegree s x (e b) % 4
  unfold centeredDegree
  omega

theorem sortedDegree_strict : StrictMono (sortedDegree s x) := by
  intro a b h
  have mono : Monotone (sortedDegree s x) := Tuple.monotone_sort _
  exact lt_of_le_of_ne (mono h.le) fun e =>
    sortedDegree_residue s x a b h.ne (congrArg (fun y => y%4) e)

variable [Fintype K]

theorem sortedDegree_sum :
    sortedDegree s x 0 + sortedDegree s x 1 + sortedDegree s x 2 + sortedDegree s x 3 = 6 := by
  have h := leastDegree_sum s x
  rw [← Fin.sum_univ_four, sortedDegree]
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp]
  simp only [centeredDegree,sum_sub_distrib, ← Nat.cast_sum, h, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  omega

/-- At even width the rank comparison is an equivalence for each tape. -/
theorem even_terminal_iff :
    (windows (2*s) 2 x).det ≠ 0 ↔
      sortedDegree s x 0 = 0 ∧ sortedDegree s x 1 = 1 ∧
      sortedDegree s x 2 = 2 ∧ sortedDegree s x 3 = 3 := by
  have hr : prefixRank s (2*s) x = 2*s ↔ LinearIndependent K (windows (2*s) 2 x).row := by
    change (windows (2*s) 2 x).rank = 2*s ↔ _
    rw [rank_eq_finrank_span_row, linearIndependent_iff_card_eq_finrank_span,
      Fintype.card_fin,eq_comm, Set.finrank]
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← linearIndependent_rows_iff_isUnit, ← hr]
  have top : prefixRank s (2*s) x ≤ 2*s := Matrix.rank_le_width _
  have h := lower_degree_iff s x (2*s)
  have ab := sortedDegree_strict s x (show (0:Fin 4) < 1 by decide)
  have bc := sortedDegree_strict s x (show (1:Fin 4) < 2 by decide)
  have cd := sortedDegree_strict s x (show (2:Fin 4) < 3 by decide)
  have sum := sortedDegree_sum s x
  constructor
  · intro eq
    have lo : 0 ≤ sortedDegree s x 0 := by
      by_contra! neg
      let a := Tuple.sort (centeredDegree s x) 0
      change (leastDegree s x a : ℤ) - 2*s < 0 at neg
      exact (ne_of_lt (h.mpr ⟨a,by omega⟩)) eq
    omega
  · rintro ⟨lo,_⟩
    by_contra ne
    obtain ⟨a,ha⟩ := h.mp (lt_of_le_of_ne top ne)
    obtain ⟨b,rfl⟩ := (Tuple.sort (centeredDegree s x)).surjective a
    have neg : sortedDegree s x b < 0 := by
      simp only [sortedDegree, Function.comp_apply, centeredDegree]
      omega
    have hi := (sortedDegree_strict s x).monotone (Fin.zero_le b)
    omega

/-- Full row rank before the odd terminal test is equivalent to membership
in the four eligible degree states. The final row still has to remove
the one remaining kernel dimension. -/
theorem odd_prefix_iff :
    prefixRank s (2*s+1) x = 2*s ↔
      terminalEligible (sortedDegree s x 0) (sortedDegree s x 1)
        (sortedDegree s x 2) (sortedDegree s x 3) := by
  have ab := sortedDegree_strict s x (show (0:Fin 4) < 1 by decide)
  have bc := sortedDegree_strict s x (show (1:Fin 4) < 2 by decide)
  have cd := sortedDegree_strict s x (show (2:Fin 4) < 3 by decide)
  have r := sortedDegree_residue s x
  have crit := terminal_eligible_iff _ _ _ _ ab bc cd (sortedDegree_sum s x)
    ⟨r 0 1 (by decide),r 0 2 (by decide),r 0 3 (by decide),
      r 1 2 (by decide),r 1 3 (by decide),r 2 3 (by decide)⟩
  have hs : ∑ i, terminalMultiplicity (sortedDegree s x i) =
      ((2*s+1:ℕ):ℤ) - prefixRank s (2*s+1) x := by
    rw [prefix_nullity_signed]
    refine (Equiv.sum_comp (Tuple.sort (centeredDegree s x))
      (terminalMultiplicity ∘ centeredDegree s x)).trans ?_
    refine sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, terminalMultiplicity, centeredDegree, signedCeiling]
    omega
  rw [Fin.sum_univ_four] at hs
  rw [← crit,hs]
  omega

/-- Every successful odd square on the full tape passes the degree test
on its prefix, whatever the three final coefficients are. -/
theorem odd_terminal_needed (y : Fin 3 → K)
    (h : (windows (2*s+1) 2 (Fin.append x y)).det ≠ 0) :
    terminalEligible (sortedDegree s x 0) (sortedDegree s x 1)
      (sortedDegree s x 2) (sortedDegree s x 3) := by
  rw [← odd_prefix_iff]
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← linearIndependent_rows_iff_isUnit] at h
  have eq : (sampled (2*s+1) (pairedTests s) x).row =
      (windows (2*s+1) 2 (Fin.append x y)).row ∘ Fin.castSucc := by
    funext i j
    change (if j.val ≤ pairedTests s i then tape x (pairedTests s i - j.val) else 0) =
      if j.val ≤ pairedTests s i then tape (Fin.append x y) (pairedTests s i - j.val) else 0
    split
    · let a := pairedTests s i - j.val
      have ha : a ≤ 4*s-1 := by unfold a pairedTests pairStart; omega
      by_cases hz : a = 0
      · simp only [tape,show pairedTests s i - j.val = 0 from hz, if_true]
      · change tape x a = tape (Fin.append x y) a
        rw [tape, tape, if_neg hz, if_neg hz, dif_pos (by omega), dif_pos (by omega)]
        exact (Fin.append_left x y ⟨a-1,by omega⟩).symm
    · rfl
  unfold prefixRank
  have li : LinearIndependent K (sampled (2*s+1) (pairedTests s) x).row := by
    rw [eq]
    exact h.comp Fin.castSucc (by intro a b he; have hh := congrArg Fin.val he; exact Fin.ext hh)
  have hr := linearIndependent_iff_card_eq_finrank_span.mp li
  rw [Fintype.card_fin] at hr
  rw [rank_eq_finrank_span_row,eq_comm]
  exact hr

end Anzis.Joint
