import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Data.Matrix.Rank
import Mathlib.RingTheory.Localization.FractionRing

namespace Orbits
open MvPolynomial
noncomputable section
abbrev V (n : ℕ) := Fin n ⊕ Fin n
abbrev Words (n : ℕ) := Fin n → Bool

def separated {K : Type} [Field K] {n : ℕ} (g : MvPolynomial (V n) K) (w : ℕ) : Prop :=
  ∃ L R : Fin w → MvPolynomial (Fin n) K, g =
    ∑ j, rename (Sum.inl : Fin n → V n) (L j) * rename (Sum.inr : Fin n → V n) (R j)

def matched (K : Type) [Field K] (n : ℕ) : MvPolynomial (V n) K :=
  ∏ i : Fin n, (X (Sum.inl i) - X (Sum.inr i))

/-- S records the already selected forms. L and R give the two forbidden flats. -/
def Selection : Prop :=
  ∀ (E : Type) [Fintype E] [DecidableEq E] (n : ℕ), 3*n ≤ Fintype.card E →
    ∀ (good : Finset E → Prop) (L R : Finset E → Finset E), good ∅ →
    (∀ S, good S → S.card < n →
      S ⊆ L S ∧ S ⊆ R S ∧ (L S).card ≤ n + S.card ∧ (R S).card ≤ n + S.card ∧
      ∀ x, x ∉ L S → x ∉ R S → good (insert x S)) →
    ∃ S, good S ∧ S.card = n

def CutBound : Prop :=
  ∀ (K : Type) [Field K] (n w : ℕ) (g : MvPolynomial (V n) K),
    g ≠ 0 → matched K n ∣ g → separated g w → 2^n ≤ w

abbrev CoordAut (K : Type) [Field K] (n : ℕ) :=
  MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K

def transformed {K : Type} [Field K] {n : ℕ} (A B : CoordAut K n) :
    MvPolynomial (V n) K :=
  ∏ i : Fin n, (rename (Sum.inl : Fin n → V n) (A (X i)) -
    rename (Sum.inr : Fin n → V n) (B (X i)))

/-- A coordinate change on either side need not be affine. -/
def TransportBound : Prop :=
  ∀ (K : Type) [Field K] (n w : ℕ) (A B : CoordAut K n) (g : MvPolynomial (V n) K),
    g ≠ 0 → transformed A B ∣ g → separated g w → 2^n ≤ w

/-- Full spark in the domain suffices for simultaneous independence under
any two linear maps with kernel dimensions at most n. -/
def ProjectedSelection : Prop :=
  ∀ (K : Type) [Field K] (M W : Type)
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (E : Type) [Fintype E] (n : ℕ) (f : E → M) (P Q : M →ₗ[K] W),
    3*n ≤ Fintype.card E →
    (∀ S : Finset E, S.card = 2*n → LinearIndepOn K f (S : Set E)) →
    Module.finrank K (LinearMap.ker P) ≤ n → Module.finrank K (LinearMap.ker Q) ≤ n →
    ∃ S : Finset E, S.card = n ∧ LinearIndepOn K (P ∘ f) (S : Set E) ∧
      LinearIndepOn K (Q ∘ f) (S : Set E)

def OrbitLemmas : Prop := Selection ∧ CutBound ∧ TransportBound ∧ ProjectedSelection
end
end Orbits
