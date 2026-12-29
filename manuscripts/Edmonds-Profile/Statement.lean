import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Combinatorics.Nullstellensatz

/-!
Components of the parameterized rank argument.
All vector spaces are over a common field K, which may be a rational function field.
-/
namespace Edmonds
open LinearMap Module

section
variable {K P B E A : Type} [Field K] [AddCommGroup P] [Module K P]
  [AddCommGroup B] [Module K B] [AddCommGroup E] [Module K E]
  [AddCommGroup A] [Module K A]

/-- In pivot coordinates the pencil sends (x,y) to (x+U z, S z)
    with z = Y(V x + T y). -/
def pencil (U : E →ₗ[K] P) (S : E →ₗ[K] A) (V : P →ₗ[K] E)
    (T : B →ₗ[K] E) (Y : E →ₗ[K] E) : P × B →ₗ[K] P × A :=
  let Z := Y.comp (V.coprod T)
  (fst K P B + U.comp Z).prod (S.comp Z)

end

/-- D represents the invertible map I + Y V U. The state contribution
    to rank is exactly the rank of S D⁻¹ Y T. -/
def RankFormula : Prop :=
  ∀ {K P B E A : Type} [Field K] [AddCommGroup P] [Module K P]
    [AddCommGroup B] [Module K B] [AddCommGroup E] [Module K E]
    [AddCommGroup A] [Module K A] [FiniteDimensional K P] [FiniteDimensional K B]
    (U : E →ₗ[K] P) (S : E →ₗ[K] A) (V : P →ₗ[K] E)
    (T : B →ₗ[K] E) (Y : E →ₗ[K] E) (D : E ≃ₗ[K] E),
    (∀ z, D z = z + Y (V (U z))) →
    finrank K (range (pencil U S V T Y)) =
    finrank K P + finrank K (range (S.comp (D.symm.toLinearMap.comp (Y.comp T))))

/-- Sparse certificate for a single unused equation. The retained equations
    common to the probes are H x = h. The free primary coordinates are π.
    The trial point w is uniquely determined by H and π. Probes at the
    origin and on each coordinate axis force a linear residual R w = b. -/
def SparseCertificate : Prop :=
  ∀ {K X W : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup W] [Module K W]
    (m : ℕ) (H : X →ₗ[K] W) (π : Fin m → X →ₗ[K] K)
    (R : X →ₗ[K] K) (h : W) (b : K) (w base : X) (axis : Fin m → X),
    (∀ u v, H u = H v → (∀ i, π i u = π i v) → u = v) →
    H w = h → H base = h → (∀ i, H (axis i) = h) →
    (∀ i, π i base = 0) →
    (∀ i, π i (axis i) ≠ 0) →
    (∀ i j, i ≠ j → π i (axis j) = 0) →
    R base = b → (∀ i, R (axis i) = b) → R w = b

/-- Positive extra-pivot multiplicities. The extra target label is either
    among these multiplicities or outside them. One free label may be used. -/
def gridSize (p : List ℕ) : ℕ := (p.map (fun x => x + 2)).prod

def GridBound : Prop :=
  ∀ p : List ℕ, (∀ a ∈ p, 0 < a) →
    3 * 2 * gridSize p ≤ 6 * 3 ^ p.sum ∧
    ∀ a : ℕ, 0 < a →
      (a + 3) * 2 * gridSize p ≤ 6 * 3 ^ (a + p.sum)

/-- A trial coordinate vector w, verified by sparse probes for every
    equation, recovers the complete solution D⁻¹ t in the image of L.
    Each H projects onto the retained equations for just that row. -/
def Completeness : Prop :=
  ∀ {K X E J : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup E] [Module K E]
    (D : E ≃ₗ[K] E) (L : X →ₗ[K] E) (rows : J → E →ₗ[K] K) (t : E) (w : X),
    (∀ u v, (∀ j, rows j u = rows j v) → u = v) →
    (∀ j, ∃ (m p : ℕ) (H : X →ₗ[K] (Fin p → K)) (π : Fin m → X →ₗ[K] K)
      (base : X) (axis : Fin m → X),
      (∀ u v, H u = H v → (∀ i, π i u = π i v) → u = v) ∧
      H base = H w ∧ (∀ i, H (axis i) = H w) ∧
      (∀ i, π i base = 0) ∧ (∀ i, π i (axis i) ≠ 0) ∧
      (∀ i l, i ≠ l → π i (axis l) = 0) ∧
      rows j (D (L base)) = rows j t ∧ (∀ i, rows j (D (L (axis i))) = rows j t)) →
    L w = D.symm t

/-- At most dimension-many Krylov vectors suffice. The field can include
    a formal line parameter τ, so no evaluation of an inverse at a pole
    is required. -/
def KrylovTest : Prop :=
  ∀ {K E : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (A : E →ₗ[K] E) (v : E) (τ : K) (D : E ≃ₗ[K] E) (U : Submodule K E),
    (∀ x, D x = x - τ • A x) →
    (∀ k : ℕ, k < finrank K E → (⇑A)^[k] v ∈ U) →
    D.symm (τ • v) ∈ U

/-- A triangular list of detecting coefficients on omitted label blocks
    charges one dimension per omitted active label. -/
def ProjectionBound : Prop :=
  ∀ {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (n : ℕ) (ρ : V →ₗ[K] (Fin n → K)) (v : Fin n → V) (U : Submodule K V),
    (∀ i, ρ (v i) i ≠ 0) → (∀ i j, i < j → ρ (v j) i = 0) →
    U ≤ ker ρ → n + finrank K U ≤ finrank K V

/-- Translation at a regular center. The vector f₀ is the response at
    the center and f₁ the response at the displaced point. -/
def Translation : Prop :=
  ∀ {K E : Type} [Field K] [AddCommGroup E] [Module K E]
    (C Z Y : E →ₗ[K] E) (D : E ≃ₗ[K] E) (t f₀ f₁ : E),
    (∀ x, D x = x - Z (C x)) →
    f₀ = Z (t + C f₀) → f₁ = (Z + Y) (t + C f₁) →
    let g := D (f₁ - f₀)
    let p := t + C f₀ + C (D.symm g)
    g = Y p ∧ p = t + C f₁

/-- Rowwise degree budgets for a polynomial matrix imply a degree bound
    for its determinant. Grids larger than each such bound suffice, including
    specializations where internal pivots are singular. -/
def DeterminantGrid : Prop :=
  ∀ {K ι σ : Type} [Field K] [Fintype ι] [DecidableEq ι] [Finite σ]
    (M : Matrix ι ι (MvPolynomial σ K)) (budget : ι → σ → ℕ) (grid : σ → Finset K),
    (∀ i j s, (M i j).degreeOf s ≤ budget i s) →
    (∀ s, (∑ i, budget i s) < (grid s).card) →
    (∀ s, M.det.degreeOf s ≤ ∑ i, budget i s) ∧
    (M.det = 0 ↔ ∀ x : σ → K, (∀ s, x s ∈ grid s) →
      ((MvPolynomial.eval x).mapMatrix M).det = 0)

/-- Finite samples imply the exact omitted equation at every regular trial
    point. Here j is the last row and column of the bordered matrix, L ignores
    that column, and R lists the retained rows followed by the omitted row. -/
def FiniteProbe : Prop :=
  ∀ {K E ι σ : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [Fintype ι] [DecidableEq ι] [Finite σ]
    (M : Matrix ι ι (MvPolynomial σ K)) (budget : ι → σ → ℕ) (grid : σ → Finset K)
    (j : ι) (L : (ι → K) →ₗ[K] E) (R : E →ₗ[K] (ι → K))
    (A : (σ → K) → E →ₗ[K] E) (t : (σ → K) → E),
    let B := fun x : σ → K => (MvPolynomial.eval x).mapMatrix M
    (∀ i l s, (M i l).degreeOf s ≤ budget i s) →
    (∀ s, (∑ i, budget i s) < (grid s).card) →
    L (Pi.single j 1) = 0 →
    (∀ x u, (B x).mulVec u = R (L u - A x (L u) - u j • t x)) →
    (∀ x, (∀ s, x s ∈ grid s) → ∀ k : ℕ, k < finrank K E →
      (⇑(A x))^[k] (t x) ∈ range L) →
    ∀ y w, w j = 1 → (∀ i, i ≠ j → (B y).mulVec w i = 0) →
    (∀ z, z j = 0 → (∀ i, i ≠ j → (B y).mulVec z i = 0) → z = 0) →
    (B y).mulVec w j = 0

/-- Data for one restriction of one unused equation. The symbol K may be
    a rational function field and y a tuple of its indeterminates. The last
    column is the homogenizing coordinate. At the probe point the unused
    row must agree with the row of the original system for all arguments.
    Its value at w is not assumed. -/
def Passed {K E : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    {n : ℕ} (last : Fin n) (D : E ≃ₗ[K] E) (L : (Fin n → K) →ₗ[K] E)
    (t : E) (row : E →ₗ[K] K) (w : Fin n → K) : Prop :=
  ∃ (s : ℕ) (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin s) K))
    (budget : Fin n → Fin s → ℕ) (grid : Fin s → Finset K)
    (R : E →ₗ[K] (Fin n → K))
    (A : (Fin s → K) → E →ₗ[K] E) (b : (Fin s → K) → E) (y : Fin s → K),
    let B := fun x : Fin s → K => (MvPolynomial.eval x).mapMatrix M
    (∀ i l z, (M i l).degreeOf z ≤ budget i z) ∧
    (∀ z, (∑ i, budget i z) < (grid z).card) ∧
    (∀ x u, (B x).mulVec u = R (L u - A x (L u) - u last • b x)) ∧
    (∀ x, (∀ z, x z ∈ grid z) → ∀ k : ℕ, k < finrank K E →
      (⇑(A x))^[k] (b x) ∈ range L) ∧
    w last = 1 ∧ (∀ i, i ≠ last → (B y).mulVec w i = 0) ∧
    (∀ z, z last = 0 → (∀ i, i ≠ last → (B y).mulVec z i = 0) → z = 0) ∧
    (∀ v, R v last = row v) ∧
    (∀ v, row (v - A y v) = row (D v)) ∧ row (b y) = row t

/-- Combining all no-growth tests. The selected rows hold by the trial
    solve. For each remaining row only base and axis probes are supplied.
    The conclusion is the full solution, including all unused rows. -/
def FiniteTrial : Prop :=
  ∀ {K E J : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (n : ℕ) (last : Fin n) (D : E ≃ₗ[K] E) (L : (Fin n → K) →ₗ[K] E)
    (rows : J → E →ₗ[K] K) (selected : J → Prop) (t : E) (w : Fin n → K),
    L (Pi.single last 1) = 0 →
    (∀ u v, (∀ j, rows j u = rows j v) → u = v) →
    (∀ j, selected j → rows j (D (L w)) = rows j t) →
    (∀ j, ¬selected j → ∃ (m p : ℕ) (H : (Fin n → K) →ₗ[K] (Fin p → K))
      (π : Fin m → (Fin n → K) →ₗ[K] K)
      (base : Fin n → K) (axis : Fin m → Fin n → K),
      (∀ u v, H u = H v → (∀ i, π i u = π i v) → u = v) ∧
      H base = H w ∧ (∀ i, H (axis i) = H w) ∧
      (∀ i, π i base = 0) ∧ (∀ i, π i (axis i) ≠ 0) ∧
      (∀ i l, i ≠ l → π i (axis l) = 0) ∧
      Passed last D L t (rows j) base ∧
      (∀ i, Passed last D L t (rows j) (axis i))) →
    L w = D.symm t

/-- Simultaneous survival on a line. Use one polynomial for the regularity
    denominator and one numerator for each block whose visibility is needed. -/
def RegularChoice : Prop :=
  ∀ {K : Type} [Field K] (n m : ℕ) (polys : Fin m → Polynomial K) (grid : Finset K),
    (∀ i, polys i ≠ 0) → (∀ i, (polys i).natDegree ≤ n) → m * n < grid.card →
    ∃ a ∈ grid, ∀ i, (polys i).eval a ≠ 0

def Claims : Prop :=
  RankFormula ∧ ProjectionBound ∧ SparseCertificate ∧ Completeness ∧
  DeterminantGrid ∧ KrylovTest ∧ GridBound ∧ Translation ∧ FiniteProbe ∧
  FiniteTrial ∧ RegularChoice
end Edmonds
