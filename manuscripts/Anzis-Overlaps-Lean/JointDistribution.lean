import JointRanks

/-! Exact joint rank counts via the four simultaneous kernel conditions.
For the incidence matrix, using all vectors of a proposed subspace gives
the same system as using a basis and avoids any basis choices. -/

namespace Anzis.Joint

open Matrix Module

noncomputable section

variable {K : Type*} [Field K]

/-- Variable part of a selected matrix. The constant column of the
coefficient system comes from the all-zero positive tape. -/
def variablePart (r : ℕ) (j : Fin 4) :
    (Fin (4*r-1) → K) →ₗ[K] Matrix (Fin (rows r j)) (Fin (2*r)) K where
  toFun x := tests r x j - tests r (0 : Fin (4*r-1) → K) j
  map_add' := by
    intro x y
    ext i l
    simp only [tests, windows, Matrix.sub_apply, Matrix.add_apply, Matrix.submatrix_apply,
      Matrix.of_apply, id_eq, tape]
    split_ifs <;> simp
  map_smul' := by
    intro c x
    ext i l
    simp only [tests, windows, Matrix.sub_apply, Matrix.smul_apply, Matrix.submatrix_apply,
      Matrix.of_apply, id_eq, tape, RingHom.id_apply]
    split_ifs <;> simp

/-- The linear system on the positive digits, restricted to all four
proposed kernel subspaces at once. -/
def equations (r : ℕ) (W : Spaces K r) :
    (Fin (4*r-1) → K) →ₗ[K] ((j : Fin 4) → W j → (Fin (rows r j) → K)) where
  toFun x := fun j v => (variablePart r j x) *ᵥ v.val
  map_add' x y := by
    funext j v
    simp only [map_add, Matrix.add_mulVec, Pi.add_apply]
  map_smul' c x := by
    funext j v
    simp only [map_smul, Matrix.smul_mulVec_assoc, Pi.smul_apply, RingHom.id_apply]

def rhs (r : ℕ) (W : Spaces K r) : (j : Fin 4) → W j → (Fin (rows r j) → K) :=
  fun j v => -((tests r (0 : Fin (4*r-1) → K) j) *ᵥ v.val)

/-- The affine conditions include the effect of the unit constant digit. -/
theorem equations_iff (r : ℕ) (W : Spaces K r) (x : Fin (4*r-1) → K) :
    equations r W x = rhs r W ↔ W ≤ kernels r x := by
  have evaluate (j : Fin 4) (v : W j) :
      equations r W x j v = rhs r W j v ↔ v.val ∈ kernels r x j := by
    change (tests r x j - tests r (0 : Fin (4*r-1) → K) j) *ᵥ v.val =
      -(tests r (0 : Fin (4*r-1) → K) j *ᵥ v.val) ↔
      v.val ∈ LinearMap.ker (tests r x j).mulVecLin
    rw [Matrix.sub_mulVec, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    rw [sub_eq_iff_eq_add, neg_add_cancel]
  constructor
  · intro h j v hv
    exact (evaluate j ⟨v,hv⟩).mp (by rw [h])
  · intro h
    funext j v
    exact (evaluate j v).mpr (h j v.property)

/-- Raw inclusion count for one tuple of subspaces. It is zero if the
right side lies outside the image, and otherwise a power of q. -/
def upperCount (r : ℕ) (W : Spaces K r) : ℕ := solutionNumber (equations r W) (rhs r W)

theorem upperCount_eq (r : ℕ) (W : Spaces K r) :
    upperCount r W = Nat.card {x : Fin (4*r-1) → K // W ≤ kernels r x} := by
  rw [upperCount, solutionNumber_eq]
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) (equations_iff r W))

private theorem spaces_finite (K : Type*) [Field K] [Finite K] (r : ℕ) :
    Finite (Spaces K r) := by
  letI : Finite (Submodule K (Fin (2*r) → K)) :=
    Finite.of_injective (fun s : Submodule K (Fin (2*r) → K) =>
      (s : Set (Fin (2*r) → K))) SetLike.coe_injective
  unfold Spaces
  infer_instance

/-- No tape sum is used in this formula. Sum the incidence-inverted
upper counts over the kernel tuples with the requested four ranks. -/
def rankFormula (K : Type*) [Field K] [Finite K] (r : ℕ) (t : Fin 4 → ℕ) : ℤ := by
  letI := spaces_finite K r
  exact inverted (upperCount (K := K) r) (fun W => readRanks r W = t)

/-- Joint rank histogram for the two lists of repeated pairs, the stack and
the prefix. Divide the count by q^(4r-1) for uniform tape probabilities. -/
theorem joint_rank_formula [Finite K] (r : ℕ) (t : Fin 4 → ℕ) :
    (Nat.card {x : Fin (4*r-1) → K // (fun j => (tests r x j).rank) = t} : ℤ) =
      rankFormula K r t := by
  letI := spaces_finite K r
  have e := inverted_count (kernels (K := K) r) (upperCount r)
    (fun W => readRanks r W = t) (upperCount_eq r)
  simp only [read_kernels] at e
  exact e

end

end Anzis.Joint
