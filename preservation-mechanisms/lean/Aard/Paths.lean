/-
AARD mechanism analysis -- paths of affine recursions, and one parameter read several times.

R92: a path of a recursion that is affine in a uniform parameter is the solution set of a linear
system; its probability, the law of a terminal quantity on it, and the criterion for the terminal
quantity to be determined.
R83 (and R76, R100): the conditional law of the next output is uniform on its feasible values, and
the lift of a shared parameter over fresh ones, in the form of orders of subgroups.
R80, R83: the size of the interface of past and future. R65: the submodular inequality over groups.
R62, R68: seeds that come from one parameter. R17: what a linear map destroys is uniform and
independent of what it keeps. R77: the overlap of two subspaces of inputs in a linear family.

Produced using Claude to execute and run the generator architecture built by Kareem Ibrahem.
-/
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Pi
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Aard.Family

open Module

namespace Aard

section Paths

variable {K Θ Y Y' : Type*} [Field K] [AddCommGroup Θ] [Module K Θ]
  [AddCommGroup Y] [Module K Y] [AddCommGroup Y'] [Module K Y']

/-- A path `A θ = b` that occurs (here `b = A θ₀`) is a translate of the kernel of `A`. -/
def pathEquivKer (A : Θ →ₗ[K] Y) (θ₀ : Θ) : {θ : Θ // A θ = A θ₀} ≃ LinearMap.ker A where
  toFun θ := ⟨θ.1 - θ₀, by rw [LinearMap.mem_ker, map_sub, θ.2, sub_self]⟩
  invFun x := ⟨x.1 + θ₀, by rw [map_add, LinearMap.mem_ker.mp x.2, zero_add]⟩
  left_inv θ := by ext; simp
  right_inv x := by ext; simp

/-- **R92, the branch law.** A path that occurs has probability `q^(-rank A)`: the number of
parameters on it, times `q^(rank A)`, is the number of all parameters. -/
theorem path_card [Module.Finite K Θ] (A : Θ →ₗ[K] Y) (θ₀ : Θ) :
    Nat.card {θ : Θ // A θ = A θ₀} * Nat.card K ^ finrank K (LinearMap.range A)
      = Nat.card Θ := by
  rw [Nat.card_congr (pathEquivKer A θ₀),
    Module.natCard_eq_pow_finrank (K := K) (V := LinearMap.ker A),
    Module.natCard_eq_pow_finrank (K := K) (V := Θ), ← pow_add]
  congr 1
  rw [add_comm]
  exact LinearMap.finrank_range_add_finrank_ker A

/-- **R92, an inconsistent system.** A path whose system `A θ = b` has no solution does not
occur. -/
theorem path_empty (A : Θ →ₗ[K] Y) (b : Y) (hb : b ∉ LinearMap.range A) :
    IsEmpty {θ : Θ // A θ = b} :=
  ⟨fun θ => hb ⟨θ.1, θ.2⟩⟩

/-- **R92, the terminal quantity.** On a path, every value that the terminal quantity `B θ` takes
is taken by the same number of parameters, `q^(d - rank (A; B))`: the quantity is uniform on its
values, which form a coset of dimension `rank (A; B) - rank A`. -/
theorem terminal_card [Module.Finite K Θ] (A : Θ →ₗ[K] Y) (B : Θ →ₗ[K] Y') (θ₀ : Θ) :
    Nat.card {θ : Θ // A θ = A θ₀ ∧ B θ = B θ₀}
        * Nat.card K ^ finrank K (LinearMap.range (A.prod B)) = Nat.card Θ := by
  have h := path_card (A.prod B) θ₀
  have e : {θ : Θ // A θ = A θ₀ ∧ B θ = B θ₀} ≃ {θ : Θ // (A.prod B) θ = (A.prod B) θ₀} :=
    Equiv.subtypeEquivRight (fun θ => by simp [Prod.ext_iff])
  rw [Nat.card_congr e]
  exact h

/-- **R92, the criterion (first form).** The terminal quantity is determined on a path exactly
when the kernel of `A` lies in the kernel of `B`, that is when the rows of `B` are combinations of
the rows of `A`. -/
theorem terminal_determined_iff (A : Θ →ₗ[K] Y) (B : Θ →ₗ[K] Y') (θ₀ : Θ) :
    (∀ θ, A θ = A θ₀ → B θ = B θ₀) ↔ LinearMap.ker A ≤ LinearMap.ker B := by
  constructor
  · intro h x hx
    have h1 : A (θ₀ + x) = A θ₀ := by rw [map_add, LinearMap.mem_ker.mp hx, add_zero]
    have h2 : B θ₀ + B x = B θ₀ := by rw [← map_add]; exact h _ h1
    rw [LinearMap.mem_ker]
    exact add_left_cancel (a := B θ₀) (by rw [h2, add_zero])
  · intro h θ hθ
    have hk : θ - θ₀ ∈ LinearMap.ker A := by rw [LinearMap.mem_ker, map_sub, hθ, sub_self]
    have h2 := LinearMap.mem_ker.mp (h hk)
    rw [map_sub] at h2
    exact sub_eq_zero.mp h2

/-- **R92, the criterion (second form).** The kernel of `A` lies in the kernel of `B` exactly when
stacking `B` under `A` does not raise the rank; so the entropy `rank (A; B) - rank A` of the
terminal quantity is `0` exactly when it is determined. -/
theorem terminal_determined_iff_rank [Module.Finite K Θ] (A : Θ →ₗ[K] Y) (B : Θ →ₗ[K] Y') :
    LinearMap.ker A ≤ LinearMap.ker B ↔
      finrank K (LinearMap.range (A.prod B)) = finrank K (LinearMap.range A) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (A.prod B)
  have h2 := LinearMap.finrank_range_add_finrank_ker A
  rw [LinearMap.ker_prod] at h1
  have hle : finrank K ↥(LinearMap.ker A ⊓ LinearMap.ker B) ≤ finrank K ↥(LinearMap.ker A) :=
    Submodule.finrank_mono inf_le_left
  constructor
  · intro h
    rw [inf_eq_left.mpr h] at h1
    omega
  · intro h
    have heq : finrank K ↥(LinearMap.ker A ⊓ LinearMap.ker B) = finrank K ↥(LinearMap.ker A) := by
      omega
    exact inf_eq_left.mp (Submodule.eq_of_le_of_finrank_eq inf_le_left heq)

/-- **R62, R68: seeds from one parameter.** Let several linear read-outs `φ i` take one uniform
parameter. The parameters that all of them annihilate are `q^(d - ρ)` in number, with `ρ` the rank
of the stack of the read-outs. For sketches whose seeds are `A_j θ` this is the kill law of the
stack, and for the rows `s Z^i` with `i` in any finite set it is the kill law with gaps. -/
theorem stack_kill_card {ι : Type*} [Fintype ι] {Z : ι → Type*} [∀ i, AddCommGroup (Z i)]
    [∀ i, Module K (Z i)] [Module.Finite K Θ] (φ : ∀ i, Θ →ₗ[K] Z i) :
    Nat.card {θ : Θ // ∀ i, φ i θ = 0}
        * Nat.card K ^ finrank K (LinearMap.range (LinearMap.pi φ)) = Nat.card Θ := by
  have h := path_card (LinearMap.pi φ) 0
  have e : {θ : Θ // ∀ i, φ i θ = 0} ≃ {θ : Θ // (LinearMap.pi φ) θ = (LinearMap.pi φ) 0} :=
    Equiv.subtypeEquivRight (fun θ => by simp [funext_iff])
  rw [Nat.card_congr e]
  exact h

/-- **R17, uniform loss.** Let `S` be any map with `A (S (A v)) = A v`, a right inverse of `A` on
its image. Every pair of a value `y` of `A` and a vector `w` of the kernel comes from exactly one
`v` with `A v = y` and `v - S (A v) = w`. So for uniform `v` the part `v - S (A v)` that `A`
destroys is uniform on the kernel and independent of `A v`. -/
theorem uniform_loss (A : Θ →ₗ[K] Y) (S : Y → Θ) (hS : ∀ v, A (S (A v)) = A v)
    (y : Y) (hy : y ∈ LinearMap.range A) (w : Θ) (hw : w ∈ LinearMap.ker A) :
    ∃! v, A v = y ∧ v - S (A v) = w := by
  obtain ⟨v₀, rfl⟩ := hy
  have hw' : A w = 0 := LinearMap.mem_ker.mp hw
  have h1 : A (S (A v₀) + w) = A v₀ := by rw [map_add, hS, hw', add_zero]
  refine ⟨S (A v₀) + w, ⟨h1, ?_⟩, ?_⟩
  · rw [h1]; abel
  · rintro v ⟨hv1, hv2⟩
    rw [hv1] at hv2
    rw [← hv2]; abel

end Paths

section Shared

/-- **R76, R83: the next output is uniform on its feasible values.** For homomorphisms `φ` (what
was read) and `ψ` (what is read next) on any group of parameters, every pair of values that occurs
is produced by as many parameters as the pair `(0, 0)`. So, given the past, each feasible next
output has the same probability. -/
theorem joint_fiber_card {G H₁ H₂ : Type*} [AddGroup G] [AddGroup H₁] [AddGroup H₂]
    (φ : G →+ H₁) (ψ : G →+ H₂) (g₀ : G) :
    Nat.card {g : G // φ g = φ g₀ ∧ ψ g = ψ g₀} = Nat.card {g : G // φ g = 0 ∧ ψ g = 0} := by
  refine Nat.card_congr
    { toFun := fun g => ⟨g.1 - g₀, by rw [map_sub, g.2.1, sub_self], by rw [map_sub, g.2.2, sub_self]⟩
      invFun := fun x => ⟨x.1 + g₀, by rw [map_add, x.2.1, zero_add], by rw [map_add, x.2.2, zero_add]⟩
      left_inv := fun g => by ext; simp
      right_inv := fun x => by ext; simp }

/-- For subgroups `H` and `K` of a commutative group, `|H ∩ K| · |H K| = |H| · |K|`. -/
theorem card_inf_mul_card_sup {G : Type*} [CommGroup G] (H K : Subgroup G) :
    Nat.card ↥(H ⊓ K) * Nat.card ↥(H ⊔ K) = Nat.card H * Nat.card K := by
  have h1 : K.relIndex (H ⊔ K) * Nat.card K = Nat.card ↥(H ⊔ K) := by
    have h := Subgroup.relIndex_mul_card (H := K) (K := H ⊔ K)
    rwa [inf_of_le_left (le_sup_right : K ≤ H ⊔ K)] at h
  have h2 : K.relIndex H * Nat.card ↥(H ⊓ K) = Nat.card H := by
    have h := Subgroup.relIndex_mul_card (H := K) (K := H)
    rwa [inf_comm] at h
  have h3 : K.relIndex (H ⊔ K) = K.relIndex H := Subgroup.relIndex_sup_right H K
  calc Nat.card ↥(H ⊓ K) * Nat.card ↥(H ⊔ K)
      = Nat.card ↥(H ⊓ K) * (K.relIndex H * Nat.card K) := by rw [← h1, h3]
    _ = K.relIndex H * Nat.card ↥(H ⊓ K) * Nat.card K := by ring
    _ = Nat.card H * Nat.card K := by rw [h2]

/-- **R83, R100: the lift as an index.** For subgroups `H` and `K` of a commutative group (the
kernels of the past and of the next evaluation), `|H ∩ K| · |G| = |H| · |K| · [G : HK]`. Given the
past, a feasible next output has probability `|H ∩ K| / |H|`; with a fresh parameter it has
`|K| / |G|`; so the lift is the index of `HK`, which is the order of the intersection of the two
subgroups of characters. -/
theorem overlap_lift {G : Type*} [CommGroup G] (H K : Subgroup G) :
    Nat.card ↥(H ⊓ K) * Nat.card G = Nat.card H * Nat.card K * (H ⊔ K).index := by
  have h4 : Nat.card ↥(H ⊔ K) * (H ⊔ K).index = Nat.card G := Subgroup.card_mul_index _
  calc Nat.card ↥(H ⊓ K) * Nat.card G
      = Nat.card ↥(H ⊓ K) * Nat.card ↥(H ⊔ K) * (H ⊔ K).index := by rw [← h4]; ring
    _ = Nat.card H * Nat.card K * (H ⊔ K).index := by rw [card_inf_mul_card_sup]

/-- **R65, the submodular inequality over groups.** If the subgroups `H` and `K` lie in a finite
subgroup `L`, then `|H| · |K| ≤ |H ∩ K| · |L|`. With `H`, `K` and `L` the kill sets of `U`, `V`
and `U ∩ V`, and `H ∩ K` the kill set of `U + V`, this is the submodularity of `U ↦ log |D(U)|`
over `Z/N`. -/
theorem submodular_card {G : Type*} [CommGroup G] (H K L : Subgroup G) [Finite L]
    (h : H ⊔ K ≤ L) : Nat.card H * Nat.card K ≤ Nat.card ↥(H ⊓ K) * Nat.card L := by
  rw [← card_inf_mul_card_sup H K]
  exact Nat.mul_le_mul_left _ (Subgroup.card_le_of_le h)

/-- The indices of two subgroups of a finite commutative group and of their meet and join. -/
theorem index_inf_mul_index_sup {G : Type*} [CommGroup G] [Finite G] (H K : Subgroup G) :
    H.index * K.index = (H ⊓ K).index * (H ⊔ K).index := by
  have h := overlap_lift H K
  have hH := Subgroup.card_mul_index H
  have hK := Subgroup.card_mul_index K
  have hI := Subgroup.card_mul_index (H ⊓ K)
  have hpos : 0 < Nat.card H * Nat.card K := Nat.mul_pos Nat.card_pos Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc Nat.card H * Nat.card K * (H.index * K.index)
      = (Nat.card H * H.index) * (Nat.card K * K.index) := by ring
    _ = Nat.card G * Nat.card G := by rw [hH, hK]
    _ = (Nat.card ↥(H ⊓ K) * (H ⊓ K).index) * Nat.card G := by rw [hI]
    _ = (H ⊓ K).index * (Nat.card ↥(H ⊓ K) * Nat.card G) := by ring
    _ = (H ⊓ K).index * (Nat.card H * Nat.card K * (H ⊔ K).index) := by rw [h]
    _ = Nat.card H * Nat.card K * ((H ⊓ K).index * (H ⊔ K).index) := by ring

/-- **R80, R83: the interface of past and future.** Let `φ` be everything read in the past and
`ψ` everything that can still be read, homomorphisms on a finite commutative group of parameters.
Then (values of the past) · (values of the future) = (values of both) · `[G : ker φ · ker ψ]`.
The index is the order of the interface `J = U ∩ S`, so for a uniform parameter the mutual
information of past and future is `log |J|`. -/
theorem interface_card {G A B : Type*} [CommGroup G] [Finite G] [Group A] [Group B]
    (φ : G →* A) (ψ : G →* B) :
    Nat.card φ.range * Nat.card ψ.range
      = Nat.card (φ.prod ψ).range * (φ.ker ⊔ ψ.ker).index := by
  rw [← Subgroup.index_ker φ, ← Subgroup.index_ker ψ, ← Subgroup.index_ker (φ.prod ψ),
    MonoidHom.ker_prod]
  exact index_inf_mul_index_sup φ.ker ψ.ker

end Shared

section Overlap

variable {K Θ X Y : Type*} [Field K] [AddCommGroup Θ] [Module K Θ]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

/-- **R77, the overlap in a linear family.** For subspaces `A` and `B` of inputs let `E(A)` and
`E(B)` be the spaces of functionals of the parameter that vanish on the kill sets, the spaces
that the two evaluations read. Then `dim (E(A) ∩ E(B)) + ρ(A + B) = ρ(A) + ρ(B)`. -/
theorem overlap_eq [FiniteDimensional K Θ] (T : Θ →ₗ[K] X →ₗ[K] Y) (A B : Submodule K X)
    (N : Submodule K Y) :
    finrank K ↥((killSet T A N).dualAnnihilator ⊓ (killSet T B N).dualAnnihilator)
        + rho T (A ⊔ B) N = rho T A N + rho T B N := by
  rw [← Submodule.dualAnnihilator_sup_eq]
  have h0 := Subspace.finrank_add_finrank_dualAnnihilator_eq (killSet T A N ⊔ killSet T B N)
  have h := Submodule.finrank_sup_add_finrank_inf_eq (killSet T A N) (killSet T B N)
  have h1 := Submodule.finrank_le (killSet T A N)
  have h2 := Submodule.finrank_le (killSet T B N)
  have h4 := Submodule.finrank_le (killSet T A N ⊓ killSet T B N)
  unfold rho
  rw [killSet_sup]
  omega

/-- **R77, the lift in a linear family.** The parameters that kill `A` and `B` number
`q^ω` times what independence of the two events would give, with `ω` the overlap:
`|K_A ∩ K_B| · |Θ| = |K_A| · |K_B| · q^ω`. -/
theorem overlap_lift_family [FiniteDimensional K Θ] (T : Θ →ₗ[K] X →ₗ[K] Y)
    (A B : Submodule K X) (N : Submodule K Y) :
    Nat.card ↥(killSet T A N ⊓ killSet T B N) * Nat.card Θ
      = Nat.card (killSet T A N) * Nat.card (killSet T B N)
        * Nat.card K ^ finrank K
          ↥((killSet T A N).dualAnnihilator ⊓ (killSet T B N).dualAnnihilator) := by
  rw [← Submodule.dualAnnihilator_sup_eq]
  have h0 := Subspace.finrank_add_finrank_dualAnnihilator_eq (killSet T A N ⊔ killSet T B N)
  have h := Submodule.finrank_sup_add_finrank_inf_eq (killSet T A N) (killSet T B N)
  rw [Module.natCard_eq_pow_finrank (K := K) (V := ↥(killSet T A N ⊓ killSet T B N)),
    Module.natCard_eq_pow_finrank (K := K) (V := Θ),
    Module.natCard_eq_pow_finrank (K := K) (V := killSet T A N),
    Module.natCard_eq_pow_finrank (K := K) (V := killSet T B N),
    ← pow_add, ← pow_add, ← pow_add]
  congr 1
  omega

end Overlap

end Aard
