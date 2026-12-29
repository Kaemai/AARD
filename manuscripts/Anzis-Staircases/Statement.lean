import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Data.Fintype.BigOperators

/-! A partial map is simple if no nonzero trajectory stays inside its domain.
    Here a forward-closed subset records the trajectory without reference to a basis. -/
noncomputable section
open scoped Classical
namespace Anzis
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def Bad (W : Submodule K V) (A : V →ₗ[K] V) : Prop :=
  ∃ S : Set V, (∃ x ∈ S, x ≠ 0) ∧ (∀ x ∈ S, x ∈ W) ∧ ∀ x ∈ S, A x ∈ S

/-- The exceptional images under one additional column, in translated coordinates. -/
def BadImage (W : Submodule K V) (A : V →ₗ[K] V) (c : V →ₗ[K] K) (y : V) : Prop :=
  Bad W (A + c.smulRight y)

def ExtensionLaw (K V : Type) [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [Fintype V] : Prop :=
  ∀ (W : Submodule K V) (A : V →ₗ[K] V) (c : V →ₗ[K] K),
    (∃ x ∈ W, c x = 1) → ¬Bad (W ⊓ LinearMap.ker c) A →
    Fintype.card {y : V // BadImage W A c y} = Fintype.card W

/-- State vectors, augmented vectors, and the uniform sample space. -/
abbrev E (K : Type) (k : ℕ) := Fin k → K
abbrev Aug (K : Type) (k : ℕ) := E K k × K
abbrev Tape (K : Type) (k : ℕ) := Fin k → Aug K k
variable {k : ℕ}

def domainOf (K : Type) [Field K] (I : Finset (Fin k)) : Submodule K (Aug K k) where
  carrier := {x | x.2 = 0 ∧ ∀ i ∈ I, x.1 i = 0}
  add_mem' := by
    rintro a b ⟨ha, ua⟩ ⟨hb, ub⟩
    exact ⟨by simp [ha,hb], fun i hi => by simp [ua i hi, ub i hi]⟩
  zero_mem' := ⟨rfl, fun _ _ => rfl⟩
  smul_mem' := by
    rintro t a ⟨ha,ua⟩
    exact ⟨by simp [ha], fun i hi => by simp [ua i hi]⟩

def col (K : Type) [Field K] (j : Fin k) : Aug K k →ₗ[K] K :=
  (LinearMap.proj j).comp (LinearMap.fst _ _ _)

def seedIn : E K k →ₗ[K] Aug K k := LinearMap.inl _ _ _
def state (T : Aug K k →ₗ[K] Aug K k) : E K k →ₗ[K] E K k :=
  (LinearMap.fst _ _ _).comp (T.comp seedIn)
def out (T : Aug K k →ₗ[K] Aug K k) : E K k →ₗ[K] K :=
  (LinearMap.snd _ _ _).comp (T.comp seedIn)

variable (A₀ : Aug K k →ₗ[K] Aug K k) (B : Finset (Fin k)) (y : Tape K k)
def filled := A₀ + ∑ j ∈ B, (col K j).smulRight (y j)

/-- Structured row recursion. When the seed is a disjoint union of chains
    terminating at B, this fills exactly the concatenated Hankel blocks. -/
def row : ℕ → (E K k →ₗ[K] K)
  | 0 => out (filled A₀ B y)
  | n+1 => (row n).comp (state A₀) +
      ∑ j ∈ B, (LinearMap.proj j : E K k →ₗ[K] K).smulRight
        (if h : n < k then (y j).1 ⟨n,h⟩ else 0)

def hankel : E K k →ₗ[K] E K k := LinearMap.pi (fun i => row A₀ B y i.val)

/-- The exact count in cross-multiplied form. Only terminal columns of the
    tape are used. The final symbol of each of those columns is padding. -/
def HankelLaw (K : Type) [Field K] [Fintype K] : Prop :=
  ∀ (k : ℕ) (A₀ : Aug K k →ₗ[K] Aug K k) (B : Finset (Fin k)),
    ¬Bad (domainOf K B) A₀ →
    Fintype.card {y : Tape K k // Function.Injective (hankel A₀ B y)} *
      (Fintype.card (Aug K k)) ^ B.card =
    Fintype.card (Tape K k) *
      ∏ i ∈ Finset.range B.card, (Fintype.card (Aug K k) - Fintype.card K ^ (k-i))


/-- In zero-based columns, the last d coordinates are terminal. -/
def ends (k d : ℕ) := Finset.univ.filter fun j : Fin k => k - d ≤ j.val

/-- For row-reversed Jacobi-Trudi, t is the offset i*d+j and the symbol
    is h_{p-k+1+t}. Unknown symbols before the last d slots of row zero
    are supplied by w. The remaining symbols are read down terminal columns. -/
def stream (d p : ℕ) (w : E K k) (y : Tape K k) (t : ℕ) : K :=
  if p+1+t < k then 0 else if p+1+t = k then 1 else
  if h : t < k-d then w ⟨t,by omega⟩ else
    let j := k-d + (t-(k-d)) % d
    let n := (t-(k-d)) / d
    if hj : j < k then
      if n = 0 then (y ⟨j,hj⟩).2
      else if hn : n-1 < k then (y ⟨j,hj⟩).1 ⟨n-1,hn⟩ else 0
    else 0

def stair (d p : ℕ) (w : E K k) (y : Tape K k) : Matrix (Fin k) (Fin k) K :=
  fun i j => stream d p w y (d*i.val+j.val)

/-- The shifted staircase with step n=d-1, bottom part p and k parts.
    The law persists for any fixed assignment w of the early free symbols. -/
def StaircaseLaw (K : Type) [Field K] [Fintype K] : Prop :=
  ∀ (k d p : ℕ), 0 < d → d ≤ k → d ≤ p → ∀ w : E K k,
    Fintype.card {y : Tape K k // (stair d p w y).det ≠ 0} *
      (Fintype.card K ^ (k+1)) ^ d =
    Fintype.card (Tape K k) *
      ∏ i ∈ Finset.range d, (Fintype.card K ^ (k+1) - Fintype.card K ^ (k-i))

/-- Positive symbol hᵢ has index i-1. The largest symbol is h_{p+d(k-1)}. -/
abbrev Symbols (K : Type) (k d p : ℕ) := Fin (p+d*(k-1)) → K

/-- Row-reversed Jacobi--Trudi matrix for λᵢ = p+(k-i)(d-1). -/
def jacobi (k d p : ℕ) (h : Symbols K k d p) : Matrix (Fin k) (Fin k) K :=
  fun i j =>
    let m := p + 1 + (d*i.val+j.val)
    if m < k then 0 else if m = k then 1 else
    if r : m-k-1 < p+d*(k-1) then h ⟨m-k-1,r⟩ else 0

/-- No padding and no prescribed positive symbols. -/
def JacobiLaw (K : Type) [Field K] [Fintype K] : Prop :=
  ∀ (k d p : ℕ), 0 < d → d ≤ k → d ≤ p →
    Fintype.card {h : Symbols K k d p // (jacobi k d p h).det ≠ 0} *
      (Fintype.card K ^ (k+1)) ^ d =
    Fintype.card K ^ (p+d*(k-1)) *
      ∏ i ∈ Finset.range d, (Fintype.card K ^ (k+1) - Fintype.card K ^ (k-i))

/-- The Anzis inequality in the range of the shifted staircase count,
    expressed with a common denominator Q^k, Q = |K|^(k+1). -/
def AnzisBound (K : Type) [Field K] [Fintype K] : Prop :=
  ∀ (k d p : ℕ), 0 < d → d ≤ k → d ≤ p →
    Fintype.card K ^ (p+d*(k-1)) *
      (∏ i ∈ Finset.range k, (Fintype.card K ^ (k+1) - Fintype.card K ^ (k-i))) ≤
    Fintype.card {h : Symbols K k d p // (jacobi k d p h).det ≠ 0} *
      (Fintype.card K ^ (k+1)) ^ k

end Anzis
