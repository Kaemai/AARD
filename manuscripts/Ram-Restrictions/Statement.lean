import Mathlib.LinearAlgebra.Matrix.Block

/- The finite image description is given before taking any cardinalities.
   A quotient datum records its kernel, with a choice of representative of
   the resulting type. The last target in the second table may be external. -/
namespace Restrictions
open Matrix
noncomputable section

variable {ι : Type} [LinearOrder ι] [Fintype ι]
abbrev Table (ι : Type) := ι → ι → Type

def sizes (T : Table ι) [∀ i j, Fintype (T i j)] : Matrix ι ι ℚ :=
  Matrix.of fun i j => (Fintype.card (T i j) : ℚ)

structure Images (z : ι) (H G Q I J : Table ι) (R : Type) where
  last : ∀ i, i ≤ z
  factorH : ∀ i j, H i j ≃ (Σ k, Q i k × I k j)
  factorG : ∀ i j, G i j ≃ (Σ k, Q i k × J k j)
  kernelDown : ∀ i j, i < j → IsEmpty (Q i j)
  zeroKernel : ∀ i, Unique (Q i i)
  injUp : ∀ i j, j < i → IsEmpty (I i j)
  identity : ∀ i, Nonempty (I i i)
  sameTargets : ∀ i j, j ≠ z → J i j ≃ I i j
  fibres : J z z ≃ R × I z z

def RestrictionFormula : Prop :=
  ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (z : ι)
    (H G Q I J : Table ι) (R : Type)
    [∀ i j, Fintype (H i j)] [∀ i j, Fintype (G i j)]
    [∀ i j, Fintype (Q i j)] [∀ i j, Fintype (I i j)]
    [∀ i j, Fintype (J i j)] [Fintype R],
    Images z H G Q I J R →
      (sizes H).det = (∏ i, (Fintype.card (I i i) : ℚ)) ∧
      (sizes H).det ≠ 0 ∧
      (sizes G).det / (sizes H).det = (Fintype.card R : ℚ)

structure PartialMap (K V : Type) [Field K] [AddCommGroup V] [Module K V] where
  dom : Submodule K V
  op : V →ₗ[K] V

section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable (A B : PartialMap K V)

def Ident (U : Submodule K V) :=
  {e : V ≃ₗ[K] V // (∀ x, x ∈ A.dom ↔ e x ∈ U) ∧
    ∀ x ∈ A.dom, e (A.op x) = B.op (e x)}

def Realized := {U : Submodule K V // U ≤ B.dom ∧ Nonempty (Ident A B U)}

abbrev Injections := {e : V ≃ₗ[K] V //
  ∀ x ∈ A.dom, e x ∈ B.dom ∧ e (A.op x) = B.op (e x)}
end

def FibreLaw : Prop :=
  ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (A B : PartialMap K V),
    Nonempty (Injections A B ≃ Realized A B × Ident A A A.dom)

def Claims : Prop := RestrictionFormula ∧ FibreLaw
end
end Restrictions
