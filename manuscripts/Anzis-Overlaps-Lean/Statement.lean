import Aggregation
import JointCriterion
import JointException
import JointTrace
import RelationsGain
import WeightedRunLaw

/-!
# Statements for the three papers on overlapping windows

The propositions here are definitions only. Verification.lean supplies
theorems explicitly, including the hypotheses in the repeated-pair reduction.
All probabilities are rational numbers obtained from finite counts.
-/

namespace Anzis.Overlaps

open Weighted
variable (K : Type) [Field K] [Fintype K]

/-- Weighted Extensions, Theorem 1, for the square experiment. -/
def Endpoint : Prop :=
  ∀ (S : Finset ℕ) (k p y δ : ℕ), 0 < δ → (∀ i ∈ S, i+δ ≤ y) →
    S.card+1 = k → p < k →
    Q K S k p y = P K S k p y - (order K)⁻¹ + J K S k p y ∧
    max 0 ((order K)⁻¹ * (1-P K S k p y) -
      (order K)⁻¹ ^ (1 + min (k-p) δ)) ≤ J K S k p y ∧
    (B K k ≤ Q K S k p y ↔ B K k - P K S k p y + (order K)⁻¹ ≤ J K S k p y)

/-- Weighted Extensions, Theorem 6, in the equivalent all-cutoffs form. -/
def AllCutoffs : Prop :=
  ∀ (S : Finset ℕ) (k p y : ℕ), (∀ j ∈ S, j < y) →
    ∀ u : ↥S, p ≤ u.val → cutoff K k p y u ≤ J K S k p y

/-- Polynomial Relations, Theorem 4, inequality and equality classification
for groups of size at most two. The first row starts at zero. -/
def SmallGroups : Prop :=
  ∀ (n L p d : ℕ) (gs : List (ℕ × ℕ)),
    Relations.separated n L ((0,d) :: gs) →
    Relations.rows (d :: Relations.sizes gs) = n → p < n →
    (∀ e ∈ d :: Relations.sizes gs, e < n) →
    Relations.bench (Fintype.card K) n ≤ Relations.matrixQ K n L p (Relations.starts ((0,d) :: gs)) ∧
    (Relations.matrixQ K n L p (Relations.starts ((0,d) :: gs)) = Relations.bench (Fintype.card K) n ↔
      p = 0 ∧ ∀ e ∈ d :: Relations.sizes gs, e = 0)

/-- Joint Ranks, Theorem 1. OneFreeClaim uses n = 2u+2 for u ≥ 1. -/
def Paired : Prop :=
  Joint.EvenClaim K ∧ Joint.OddClaim K ∧ Joint.OneFreeClaim K ∧
    Joint.prob K 2 1 2 = Joint.B (Fintype.card K) 1

/-- Universal square window comparison, an open target in this project.
For a one-row square the final start is zero. -/
def GeneralBound : Prop :=
  ∀ (S : Finset ℕ) (k p y : ℕ), 0 ∈ insert y S → (∀ i ∈ S, i < y) →
    S.card+1 = k → p < k → B K k ≤ Q K S k p y

/-- The corresponding open lower bound on deficient histories. -/
def Compensation : Prop :=
  ∀ (S : Finset ℕ) (k p y : ℕ), 0 ∈ insert y S → (∀ i ∈ S, i < y) →
    S.card+1 = k → p < k → B K k - P K S k p y + (order K)⁻¹ ≤ J K S k p y

end Anzis.Overlaps
