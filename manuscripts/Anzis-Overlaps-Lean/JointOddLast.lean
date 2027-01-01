import JointExtremeTerminal
import JointExtremeAverage
import JointTerminalPayoff

/-!
# Completing an odd square on the original tape

The first 2s rows of width 2s+1 are determined by the first 4s−1
random coefficients. The last row uses just three fresh coefficients.
A nonzero vector in the prefix kernel is detected by that row precisely
when the corresponding affine expression is nonzero.
-/

noncomputable section
namespace Anzis.Joint

open Matrix Module Finset
open scoped Classical
variable {K : Type*} [Field K] (s : ℕ) (x : Fin (4*s-1) → K)

/-- The actual prefix on 2s+1 columns. -/
def oddPrefixMap : (Fin (2*s+1) → K) →ₗ[K] (Fin (2*s) → K) :=
  (sampled (2*s+1) (pairedTests s) x).mulVecLin

/-- Last-row evaluation after appending exactly three new coefficients. -/
def oddLastTest (y : Fin 3 → K) : (Fin (2*s+1) → K) →ₗ[K] K :=
  (LinearMap.proj (Fin.last (2*s))).comp (windows (2*s+1) 2 (Fin.append x y)).mulVecLin

private theorem prefixColumnEq (y : Fin 3 → K) (i : Fin (2*s)) (j : Fin (2*s+1)) :
    windows (2*s+1) 2 (Fin.append x y) i.castSucc j =
      sampled (2*s+1) (pairedTests s) x i j := by
  change (if j.val ≤ pairedTests s i then tape (Fin.append x y) (pairedTests s i - j.val) else 0) =
    if j.val ≤ pairedTests s i then tape x (pairedTests s i - j.val) else 0
  split
  · let a := pairedTests s i - j.val
    have ha : a ≤ 4*s-1 := by unfold a pairedTests pairStart; omega
    by_cases hz : a = 0
    · simp only [tape,show pairedTests s i - j.val = 0 from hz, if_true]
    · change tape (Fin.append x y) a = tape x a
      rw [tape, tape, if_neg hz, if_neg hz, dif_pos (by omega), dif_pos (by omega)]
      exact Fin.append_left x y ⟨a-1,by omega⟩
  · rfl

private theorem odd_inj (y : Fin 3 → K) :
    Function.Injective (windows (2*s+1) 2 (Fin.append x y)).mulVec ↔
      Function.Injective ((oddPrefixMap s x).prod (oddLastTest s x y)) := by
  have old (v : Fin (2*s+1) → K) (i : Fin (2*s)) :
      (windows (2*s+1) 2 (Fin.append x y) *ᵥ v) i.castSucc = oddPrefixMap s x v i := by
    change (∑ j, windows (2*s+1) 2 (Fin.append x y) i.castSucc j * v j) =
      ∑ j, sampled (2*s+1) (pairedTests s) x i j * v j
    simp_rw [prefixColumnEq]
  constructor
  · intro hinj v w e
    apply hinj
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact congrArg Prod.snd e
    · rw [old,old]
      exact congrFun (congrArg Prod.fst e) j
  · intro hinj v w e
    apply hinj
    apply Prod.ext
    · change oddPrefixMap s x v = oddPrefixMap s x w
      funext i
      rw [← old, ← old,e]
    · exact congrFun e (Fin.last _)

/-- The odd prefix always has a nonzero kernel vector. -/
theorem odd_witness :
    ∃ v, v ≠ 0 ∧ oddPrefixMap s x v = 0 := by
  by_contra! h
  have ker : LinearMap.ker (oddPrefixMap s x) = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    change v = 0
    exact by_contra fun ne => h v ne (LinearMap.mem_ker.mp hv)
  have hr := (oddPrefixMap s x).finrank_range_add_finrank_ker
  rw [ker,finrank_bot,finrank_pi,Fintype.card_fin] at hr
  have bound := (sampled (2*s+1) (pairedTests s) x).rank_le_height
  change finrank K (LinearMap.range (oddPrefixMap s x)) ≤ 2*s at bound
  omega

/-- The actual square is invertible exactly when the prefix is eligible
and the last row detects any fixed nonzero member of the prefix kernel. -/
theorem odd_detect_iff [Fintype K] (y : Fin 3 → K)
    (v : Fin (2*s+1) → K) (hv : v ≠ 0) (hz : oddPrefixMap s x v = 0) :
    (windows (2*s+1) 2 (Fin.append x y)).det ≠ 0 ↔
      terminalEligible (sortedDegree s x 0) (sortedDegree s x 1)
        (sortedDegree s x 2) (sortedDegree s x 3) ∧ oddLastTest s x y v ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit,
    odd_inj,terminal_injective_iff _ _ v hv hz,← odd_prefix_iff]
  have hr := (oddPrefixMap s x).finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at hr
  change prefixRank s (2*s+1) x + _ = _ at hr
  exact and_congr_left fun _ => by omega

theorem odd_first_test (hs : 1 ≤ s) (v : Fin (2*s+1) → K)
    (hz : oddPrefixMap s x v = 0)
    (h₀ : v ⟨0, by omega⟩ = 0) (h₁ : v ⟨1, by omega⟩ = 0) :
    v ⟨2, by omega⟩ = 0 := by
  have h := congrFun hz ⟨0,by omega⟩
  change (∑ j, sampled (2*s+1) (pairedTests s) x ⟨0,by omega⟩ j * v j) = 0 at h
  have eq : pairedTests s ⟨0,by omega⟩ = 2 := by simp [pairedTests,pairStart]
  simp only [sampled, of_apply, eq] at h
  rw [sum_eq_single_of_mem (⟨2,by omega⟩ : Fin (2*s+1)) (mem_univ _)] at h
  · simpa [tape] using h
  · intro i _ hi
    have ne : i.val ≠ 2 := fun e => hi (Fin.ext e)
    by_cases h : i.val ≤ 2
    · have h' : v i = 0 := by
        rcases (show i.val = 0 ∨ i.val = 1 by omega) with e | e
        · rw [show i = ⟨0,by omega⟩ from Fin.ext e,h₀]
        · rw [show i = ⟨1,by omega⟩ from Fin.ext e,h₁]
      rw [h',mul_zero]
    · rw [if_neg h,zero_mul]

end Anzis.Joint
