/-
Linear families, relative kernels, the kill law and the kernel law, stated as in the report,
with the Krylov family as an instance.

This analysis was produced using Claude to execute and run the generator architecture built by
Kareem Ibrahem.

R1 (kill law).  For a linear family `T : Θ × X → Y` over a finite field with `q` elements and
subspaces `U ≤ X`, `N ≤ Y`, the parameters `θ` with `T_θ U ⊆ N` form a subspace of `Θ` of
codimension `ρ_N(U)`, so their number times `q ^ ρ_N(U)` is the number of all parameters
(`kill_law`, `card_killSet`).  The evaluation rank `ρ_N(U)` is the rank of the evaluation map
`θ ↦ (T_θ restricted to U, read modulo N)` (`rho_eq_finrank_range`).

R2 (kernel law).  The number of parameters whose relative kernel `K_θ(W, N)` is exactly `U` is
`∑_{U ≤ V ≤ W} μ(U, V) · q ^ (dim Θ − ρ_N(V))`, with `μ` the Möbius function of the lattice of
subspaces (`kernel_law_rel`; `kernel_law_fiber` and `kernel_law` are the cases `W = X` and
`U = 0`).  The Möbius function is the one of Mathlib's incidence algebra; its classical value
`μ(U, V) = (-1)^d q^(d(d-1)/2)` for `dim V/U = d` is not formalized here.

A1(i), the Krylov case.  For the Krylov sketch `O_m(Z, s) x = (s · Zⁱ x)_{i < m}` the evaluation
rank of a subspace `U` is the dimension of its Krylov span `U + ZU + … + Z^(m-1) U`
(`rho_krylov_subspace`), the seeds that send `U` to zero number `q ^ (n − that dimension)`
(`krylov_kill_law`), and the number of seeds whose sketch is injective on `W` is
`∑_{V ≤ W} μ(0, V) · q ^ (n − dim D_m(V))` (`krylov_preservation_law`).
-/
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Aard

open Module Finset

section Family

variable {K Θ X Y : Type*} [Field K] [AddCommGroup Θ] [Module K Θ]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

/-- The relative kernel `K_θ(W, N) = {w ∈ W : T_θ w ∈ N}` of a linear family `T`. -/
def relKer (T : Θ →ₗ[K] X →ₗ[K] Y) (θ : Θ) (W : Submodule K X) (N : Submodule K Y) :
    Submodule K X :=
  W ⊓ N.comap (T θ)

/-- The parameters that send `U` into `N`: a subspace of the parameter space. -/
def killSet (T : Θ →ₗ[K] X →ₗ[K] Y) (U : Submodule K X) (N : Submodule K Y) :
    Submodule K Θ where
  carrier := {θ | ∀ u ∈ U, T θ u ∈ N}
  add_mem' := by
    intro a b ha hb u hu
    have := N.add_mem (ha u hu) (hb u hu)
    simpa using this
  zero_mem' := by
    intro u _
    simp
  smul_mem' := by
    intro c a ha u hu
    have := N.smul_mem c (ha u hu)
    simpa using this

theorem mem_killSet {T : Θ →ₗ[K] X →ₗ[K] Y} {U : Submodule K X} {N : Submodule K Y} {θ : Θ} :
    θ ∈ killSet T U N ↔ ∀ u ∈ U, T θ u ∈ N :=
  Iff.rfl

/-- A parameter kills `U` exactly when `U` lies in its relative kernel on any `W` containing `U`. -/
theorem le_relKer_iff {T : Θ →ₗ[K] X →ₗ[K] Y} {θ : Θ} {U W : Submodule K X}
    {N : Submodule K Y} (hUW : U ≤ W) : U ≤ relKer T θ W N ↔ θ ∈ killSet T U N := by
  constructor
  · intro h u hu
    exact (h hu).2
  · intro h u hu
    exact ⟨hUW hu, h u hu⟩

/-- Preservation: the relative kernel is zero exactly when no nonzero vector of `W` is sent
into `N`. -/
theorem relKer_eq_bot_iff {T : Θ →ₗ[K] X →ₗ[K] Y} {θ : Θ} {W : Submodule K X}
    {N : Submodule K Y} : relKer T θ W N = ⊥ ↔ ∀ w ∈ W, T θ w ∈ N → w = 0 := by
  rw [Submodule.eq_bot_iff]
  constructor
  · intro h w hw hN
    exact h w ⟨hw, hN⟩
  · intro h w hw
    exact h w hw.1 hw.2

/-- The evaluation rank `ρ_N(U)`, defined as in the report: the codimension of the kill set. -/
noncomputable def rho (T : Θ →ₗ[K] X →ₗ[K] Y) (U : Submodule K X) (N : Submodule K Y) : ℕ :=
  finrank K Θ - finrank K (killSet T U N)

/-- The evaluation map of `U` modulo `N`: `θ ↦ (u ↦ T_θ u mod N)`. -/
def evalMap (T : Θ →ₗ[K] X →ₗ[K] Y) (U : Submodule K X) (N : Submodule K Y) :
    Θ →ₗ[K] U →ₗ[K] Y ⧸ N where
  toFun θ := N.mkQ ∘ₗ T θ ∘ₗ U.subtype
  map_add' a b := by
    ext u
    simp
  map_smul' c a := by
    ext u
    simp

theorem ker_evalMap (T : Θ →ₗ[K] X →ₗ[K] Y) (U : Submodule K X) (N : Submodule K Y) :
    LinearMap.ker (evalMap T U N) = killSet T U N := by
  ext θ
  simp only [LinearMap.mem_ker, mem_killSet]
  constructor
  · intro h u hu
    have := congrArg (fun f => f ⟨u, hu⟩) h
    simpa [evalMap, Submodule.Quotient.mk_eq_zero] using this
  · intro h
    ext ⟨u, hu⟩
    simpa [evalMap, Submodule.Quotient.mk_eq_zero] using h u hu

/-- `ρ_N(U)` is the rank of the evaluation map. -/
theorem rho_eq_finrank_range [Module.Finite K Θ] (T : Θ →ₗ[K] X →ₗ[K] Y) (U : Submodule K X)
    (N : Submodule K Y) : rho T U N = finrank K (LinearMap.range (evalMap T U N)) := by
  have h := LinearMap.finrank_range_add_finrank_ker (evalMap T U N)
  rw [ker_evalMap] at h
  unfold rho
  omega

/-- **R1, the kill law**, as a count: the number of parameters `θ` with `T_θ U ⊆ N`, times
`q ^ ρ_N(U)`, is the number of all parameters.  So `Pr[T_θ U ⊆ N] = q ^ (-ρ_N(U))` for a uniform
parameter. -/
theorem kill_law [Module.Finite K Θ] (T : Θ →ₗ[K] X →ₗ[K] Y) (U : Submodule K X)
    (N : Submodule K Y) :
    Nat.card (killSet T U N) * Nat.card K ^ rho T U N = Nat.card Θ := by
  have hle : finrank K (killSet T U N) ≤ finrank K Θ := Submodule.finrank_le _
  rw [Module.natCard_eq_pow_finrank (K := K) (V := killSet T U N),
    Module.natCard_eq_pow_finrank (K := K) (V := Θ), ← pow_add, rho]
  congr 1
  omega

/-- The kill set has `q ^ (dim Θ - ρ_N(U))` elements. -/
theorem card_killSet [Module.Finite K Θ] (T : Θ →ₗ[K] X →ₗ[K] Y) (U : Submodule K X)
    (N : Submodule K Y) :
    Nat.card (killSet T U N) = Nat.card K ^ (finrank K Θ - rho T U N) := by
  have hle : finrank K (killSet T U N) ≤ finrank K Θ := Submodule.finrank_le _
  rw [Module.natCard_eq_pow_finrank (K := K) (V := killSet T U N), rho]
  congr 1
  omega

/-- Kill events are monotone: a larger subspace is killed by fewer parameters. -/
theorem killSet_anti (T : Θ →ₗ[K] X →ₗ[K] Y) {U V : Submodule K X} (h : U ≤ V)
    (N : Submodule K Y) : killSet T V N ≤ killSet T U N := by
  intro θ hθ u hu
  exact hθ u (h hu)

/-- Killing `U₁` and `U₂` is killing their sum (R18 in the form used there). -/
theorem killSet_sup (T : Θ →ₗ[K] X →ₗ[K] Y) (U₁ U₂ : Submodule K X) (N : Submodule K Y) :
    killSet T (U₁ ⊔ U₂) N = killSet T U₁ N ⊓ killSet T U₂ N := by
  ext θ
  constructor
  · intro h
    exact ⟨killSet_anti T le_sup_left N h, killSet_anti T le_sup_right N h⟩
  · rintro ⟨h₁, h₂⟩ u hu
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hu
    have := N.add_mem (h₁ a ha) (h₂ b hb)
    simpa using this

end Family

section Krylov

variable {K : Type*} [Field K] {n : ℕ}

open Matrix

/-- The Krylov family of `Z` with `m` rows: `O_m(Z, s) x = (s · Zⁱ x)_{i < m}`. -/
def krylov (Z : Matrix (Fin n) (Fin n) K) (m : ℕ) :
    (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin m → K) :=
  LinearMap.mk₂ K (fun s x i => s ⬝ᵥ ((Z ^ (i : ℕ)) *ᵥ x))
    (by intro s₁ s₂ x; ext i; simp [add_dotProduct])
    (by intro c s x; ext i; simp [smul_dotProduct])
    (by intro s x₁ x₂; ext i; simp [mulVec_add, dotProduct_add])
    (by intro c s x; ext i; simp [mulVec_smul, dotProduct_smul])

@[simp]
theorem krylov_apply (Z : Matrix (Fin n) (Fin n) K) (m : ℕ) (s x : Fin n → K) (i : Fin m) :
    krylov Z m s x i = s ⬝ᵥ ((Z ^ (i : ℕ)) *ᵥ x) :=
  rfl

/-- The Krylov matrix of `x`, with the rows `x, Zx, …, Z^(m-1) x`. -/
def krylovMatrix (Z : Matrix (Fin n) (Fin n) K) (m : ℕ) (x : Fin n → K) :
    Matrix (Fin m) (Fin n) K :=
  Matrix.of fun i => (Z ^ (i : ℕ)) *ᵥ x

/-- A seed kills `x` exactly when it is orthogonal to `x, Zx, …, Z^(m-1) x`. -/
theorem mem_killSet_krylov (Z : Matrix (Fin n) (Fin n) K) (m : ℕ) (x s : Fin n → K) :
    s ∈ killSet (krylov Z m) (K ∙ x) ⊥ ↔ ∀ i : Fin m, s ⬝ᵥ ((Z ^ (i : ℕ)) *ᵥ x) = 0 := by
  rw [mem_killSet]
  constructor
  · intro h i
    have := h x (Submodule.mem_span_singleton_self x)
    rw [Submodule.mem_bot] at this
    simpa using congrFun this i
  · intro h u hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    rw [Submodule.mem_bot]
    ext i
    simp [mulVec_smul, dotProduct_smul, h i]

theorem killSet_krylov_eq_ker (Z : Matrix (Fin n) (Fin n) K) (m : ℕ) (x : Fin n → K) :
    killSet (krylov Z m) (K ∙ x) ⊥ = LinearMap.ker (krylovMatrix Z m x).mulVecLin := by
  ext s
  rw [mem_killSet_krylov, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro h
    ext i
    show ((Z ^ (i : ℕ)) *ᵥ x) ⬝ᵥ s = 0
    rw [dotProduct_comm]
    exact h i
  · intro h i
    have := congrFun h i
    change ((Z ^ (i : ℕ)) *ᵥ x) ⬝ᵥ s = 0 at this
    rw [dotProduct_comm] at this
    exact this

/-- **A1(i), the evaluation rank of a vector under the Krylov family** is the dimension of the
span of `x, Zx, …, Z^(m-1) x`. -/
theorem rho_krylov (Z : Matrix (Fin n) (Fin n) K) (m : ℕ) (x : Fin n → K) :
    rho (krylov Z m) (K ∙ x) ⊥ =
      finrank K (Submodule.span K (Set.range fun i : Fin m => (Z ^ (i : ℕ)) *ᵥ x)) := by
  have h := LinearMap.finrank_range_add_finrank_ker (krylovMatrix Z m x).mulVecLin
  have hr : (krylovMatrix Z m x).rank =
      finrank K (Submodule.span K (Set.range fun i : Fin m => (Z ^ (i : ℕ)) *ᵥ x)) := by
    rw [Matrix.rank_eq_finrank_span_row]
    rfl
  rw [← hr]
  unfold rho
  rw [killSet_krylov_eq_ker]
  unfold Matrix.rank
  omega

/-- **A1(i) as a count**: the seeds `s` with `O_m(Z, s) x = 0`, times `q ^ D`, number `q ^ n`,
where `D` is the dimension of the span of `x, Zx, …, Z^(m-1) x`. -/
theorem krylov_kill_card (Z : Matrix (Fin n) (Fin n) K) (m : ℕ) (x : Fin n → K) :
    Nat.card {s : Fin n → K // ∀ i : Fin m, s ⬝ᵥ ((Z ^ (i : ℕ)) *ᵥ x) = 0} *
        Nat.card K ^ finrank K (Submodule.span K (Set.range fun i : Fin m => (Z ^ (i : ℕ)) *ᵥ x)) =
      Nat.card K ^ n := by
  have h := kill_law (krylov Z m) (K ∙ x) ⊥
  rw [rho_krylov] at h
  have hc : Nat.card (killSet (krylov Z m) (K ∙ x) ⊥) =
      Nat.card {s : Fin n → K // ∀ i : Fin m, s ⬝ᵥ ((Z ^ (i : ℕ)) *ᵥ x) = 0} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun s => mem_killSet_krylov Z m x s)
  rw [hc] at h
  rw [h, Nat.card_fun, Nat.card_fin]

/-- The Krylov span `D_m(U) = U + ZU + … + Z^(m-1) U` of a subspace. -/
def krylovSpan (Z : Matrix (Fin n) (Fin n) K) (m : ℕ) (U : Submodule K (Fin n → K)) :
    Submodule K (Fin n → K) :=
  ⨆ i : Fin m, U.map (Z ^ (i : ℕ)).mulVecLin

/-- A seed kills `U` exactly when its dot product vanishes on the Krylov span of `U`. -/
theorem mem_killSet_krylov_iff (Z : Matrix (Fin n) (Fin n) K) (m : ℕ)
    (U : Submodule K (Fin n → K)) (s : Fin n → K) :
    s ∈ killSet (krylov Z m) U ⊥ ↔
      dotProductEquiv K (Fin n) s ∈ (krylovSpan Z m U).dualAnnihilator := by
  rw [mem_killSet, Submodule.mem_dualAnnihilator]
  constructor
  · intro h w hw
    show s ⬝ᵥ w = 0
    refine Submodule.iSup_induction (fun i : Fin m => U.map (Z ^ (i : ℕ)).mulVecLin)
      (motive := fun w => s ⬝ᵥ w = 0) hw ?_ ?_ ?_
    · rintro i _ ⟨u, hu, rfl⟩
      have := h u hu
      rw [Submodule.mem_bot] at this
      simpa using congrFun this i
    · simp
    · intro a b ha hb
      rw [dotProduct_add, ha, hb, add_zero]
  · intro h u hu
    rw [Submodule.mem_bot]
    ext i
    have := h ((Z ^ (i : ℕ)) *ᵥ u) (Submodule.mem_iSup_of_mem i ⟨u, hu, rfl⟩)
    simpa using this

/-- **A1(i), the evaluation rank of a subspace under the Krylov family** is the dimension of
its Krylov span `U + ZU + … + Z^(m-1) U`. -/
theorem rho_krylov_subspace (Z : Matrix (Fin n) (Fin n) K) (m : ℕ)
    (U : Submodule K (Fin n → K)) :
    rho (krylov Z m) U ⊥ = finrank K (krylovSpan Z m U) := by
  have hk : killSet (krylov Z m) U ⊥ =
      (krylovSpan Z m U).dualAnnihilator.comap (dotProductEquiv K (Fin n)).toLinearMap := by
    ext s
    exact mem_killSet_krylov_iff Z m U s
  have h1 : finrank K (killSet (krylov Z m) U ⊥) =
      finrank K (krylovSpan Z m U).dualAnnihilator := by
    rw [hk]
    exact LinearEquiv.finrank_eq (LinearEquiv.ofSubmodule' _ _)
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq (krylovSpan Z m U)
  have h3 : finrank K (Fin n → K) = n := Module.finrank_fin_fun K
  unfold rho
  omega

/-- **A1(i), the Krylov kill law**: the seeds `s` with `O_m(Z, s) U = 0`, times `q ^ D`, number
`q ^ n`, where `D` is the dimension of the Krylov span of `U`. -/
theorem krylov_kill_law (Z : Matrix (Fin n) (Fin n) K) (m : ℕ) (U : Submodule K (Fin n → K)) :
    Nat.card {s : Fin n → K // ∀ u ∈ U, ∀ i : Fin m, s ⬝ᵥ ((Z ^ (i : ℕ)) *ᵥ u) = 0} *
        Nat.card K ^ finrank K (krylovSpan Z m U) = Nat.card K ^ n := by
  have h := kill_law (krylov Z m) U ⊥
  rw [rho_krylov_subspace] at h
  have hc : Nat.card (killSet (krylov Z m) U ⊥) =
      Nat.card {s : Fin n → K // ∀ u ∈ U, ∀ i : Fin m, s ⬝ᵥ ((Z ^ (i : ℕ)) *ᵥ u) = 0} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun s => ?_)
    rw [mem_killSet]
    constructor
    · intro h u hu i
      have := h u hu
      rw [Submodule.mem_bot] at this
      simpa using congrFun this i
    · intro h u hu
      rw [Submodule.mem_bot]
      ext i
      simpa using h u hu i
  rw [hc] at h
  rw [h, Nat.card_fun, Nat.card_fin]

end Krylov

section Moebius

open IncidenceAlgebra

open Classical in
/-- Möbius inversion for the fibres of a map into a finite ordered set with a top element. -/
theorem card_fiber_eq_sum_mu {α Θ : Type*} [PartialOrder α] [OrderTop α] [LocallyFiniteOrder α]
    [Fintype Θ] (k : Θ → α) (x : α) :
    ((univ.filter fun θ => k θ = x).card : ℤ) =
      ∑ y ∈ Ici x, mu ℤ x y * ((univ.filter fun θ => y ≤ k θ).card : ℤ) := by
  refine moebius_inversion_top (𝕜 := ℤ) (fun x => ((univ.filter fun θ => k θ = x).card : ℤ))
    (fun y => ((univ.filter fun θ => y ≤ k θ).card : ℤ)) ?_ x
  intro y
  have H : Set.MapsTo k (univ.filter fun θ => y ≤ k θ : Finset Θ) (Ici y : Finset α) := by
    intro θ hθ
    simpa using hθ
  rw [card_eq_sum_card_fiberwise H]
  push_cast
  refine sum_congr rfl fun z hz => ?_
  congr 2
  ext θ
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    exact ⟨h ▸ mem_Ici.1 hz, h⟩

variable {K Θ X Y : Type*} [Field K] [AddCommGroup Θ] [Module K Θ]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

/-- The lattice of subspaces of a finite space is finite. -/
noncomputable local instance submoduleFintype [Finite X] : Fintype (Submodule K X) :=
  Fintype.ofFinite _

open Classical in
/-- Intervals in the lattice of subspaces of a finite space are finite. -/
noncomputable local instance submoduleLocallyFinite [Finite X] :
    LocallyFiniteOrder (Submodule K X) :=
  Fintype.toLocallyFiniteOrder

open Classical in
/-- **R2 in Möbius form, every kernel.**  For a linear family on a finite space `X`, the number
of parameters whose relative kernel on `X` modulo `N` is exactly `U` is the sum over the
subspaces `V ≥ U` of `μ(U, V)` times the number of parameters that kill `V`.  Here `μ` is the
Möbius function of the lattice of subspaces. -/
theorem kernel_law_fiber_moebius [Fintype Θ] [Finite X] (T : Θ →ₗ[K] X →ₗ[K] Y)
    (N : Submodule K Y) (U : Submodule K X) :
    ((univ.filter fun θ : Θ => relKer T θ ⊤ N = U).card : ℤ) =
      ∑ V ∈ Ici U, mu ℤ U V * (Nat.card (killSet T V N) : ℤ) := by
  refine (card_fiber_eq_sum_mu (fun θ => relKer T θ ⊤ N) U).trans ?_
  refine sum_congr rfl fun V _ => ?_
  congr 2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext θ
  simp [le_relKer_iff (T := T) (θ := θ) (N := N) (le_top : V ≤ ⊤)]

open Classical in
/-- **R2, every kernel**, with the kill law inserted: the number of parameters whose relative
kernel is exactly `U` is `∑_{V ≥ U} μ(U, V) · q ^ (dim Θ − ρ_N(V))`. -/
theorem kernel_law_fiber [Fintype Θ] [Finite X] (T : Θ →ₗ[K] X →ₗ[K] Y) (N : Submodule K Y)
    (U : Submodule K X) :
    ((univ.filter fun θ : Θ => relKer T θ ⊤ N = U).card : ℤ) =
      ∑ V ∈ Ici U, mu ℤ U V * ((Nat.card K : ℤ) ^ (finrank K Θ - rho T V N)) := by
  have e : ∀ V : Submodule K X, (Nat.card (killSet T V N) : ℤ) =
      (Nat.card K : ℤ) ^ (finrank K Θ - rho T V N) := by
    intro V
    rw [card_killSet]
    push_cast
    rfl
  have h := kernel_law_fiber_moebius T N U
  simp only [e] at h
  convert h

open Classical in
/-- **R2 at kernel zero**: the number of parameters with zero relative kernel is
`∑_U μ(⊥, U) · q ^ (dim Θ − ρ_N(U))`, the sum over all subspaces `U` of `X`. -/
theorem kernel_law [Fintype Θ] [Finite X] (T : Θ →ₗ[K] X →ₗ[K] Y) (N : Submodule K Y) :
    ((univ.filter fun θ : Θ => relKer T θ ⊤ N = ⊥).card : ℤ) =
      ∑ U : Submodule K X, mu ℤ ⊥ U * ((Nat.card K : ℤ) ^ (finrank K Θ - rho T U N)) := by
  have h := kernel_law_fiber T N ⊥
  rw [Ici_bot] at h
  convert h

/-- The family restricted to a subspace `W` of the source. -/
def restrictFamily (T : Θ →ₗ[K] X →ₗ[K] Y) (W : Submodule K X) : Θ →ₗ[K] W →ₗ[K] Y :=
  (LinearMap.lcomp K Y W.subtype).comp T

@[simp]
theorem restrictFamily_apply (T : Θ →ₗ[K] X →ₗ[K] Y) (W : Submodule K X) (θ : Θ) (w : W) :
    restrictFamily T W θ w = T θ w :=
  rfl

theorem relKer_restrictFamily (T : Θ →ₗ[K] X →ₗ[K] Y) (W : Submodule K X) (θ : Θ)
    (N : Submodule K Y) :
    relKer (restrictFamily T W) θ ⊤ N = (relKer T θ W N).comap W.subtype := by
  ext w
  simp [relKer]

theorem killSet_restrictFamily (T : Θ →ₗ[K] X →ₗ[K] Y) (W : Submodule K X) (V : Submodule K W)
    (N : Submodule K Y) :
    killSet (restrictFamily T W) V N = killSet T (V.map W.subtype) N := by
  ext θ
  simp only [mem_killSet]
  constructor
  · rintro h u ⟨v, hv, rfl⟩
    exact h v hv
  · intro h v hv
    exact h _ (Submodule.mem_map_of_mem hv)

theorem rho_restrictFamily (T : Θ →ₗ[K] X →ₗ[K] Y) (W : Submodule K X) (V : Submodule K W)
    (N : Submodule K Y) :
    rho (restrictFamily T W) V N = rho T (V.map W.subtype) N := by
  unfold rho
  rw [killSet_restrictFamily]

/-- A relative kernel on `W` is the image of a subspace `U` of `W` exactly when the kernel of
the restricted family is `U`. -/
theorem relKer_eq_map_iff (T : Θ →ₗ[K] X →ₗ[K] Y) (W : Submodule K X) (θ : Θ)
    (N : Submodule K Y) (U : Submodule K W) :
    relKer T θ W N = U.map W.subtype ↔ relKer (restrictFamily T W) θ ⊤ N = U := by
  rw [relKer_restrictFamily]
  constructor
  · intro h
    rw [h, Submodule.comap_map_eq_of_injective W.injective_subtype]
  · intro h
    rw [← h, Submodule.map_comap_subtype]
    exact (inf_eq_right.2 inf_le_left).symm

open Classical in
/-- **R2 with relative kernels.**  For a subspace `W` of a finite space `X`, a subspace `N` of
the target and a subspace `U` of `W`, the number of parameters whose relative kernel
`K_θ(W, N)` is exactly `U` is `∑_{U ≤ V ≤ W} μ(U, V) · q ^ (dim Θ − ρ_N(V))`. -/
theorem kernel_law_rel [Fintype Θ] [Finite X] (T : Θ →ₗ[K] X →ₗ[K] Y) (W : Submodule K X)
    (N : Submodule K Y) (U : Submodule K W) :
    ((univ.filter fun θ : Θ => relKer T θ W N = U.map W.subtype).card : ℤ) =
      ∑ V ∈ Ici U, mu ℤ U V *
        ((Nat.card K : ℤ) ^ (finrank K Θ - rho T (V.map W.subtype) N)) := by
  have h := kernel_law_fiber (restrictFamily T W) N U
  simp only [rho_restrictFamily] at h
  rw [← h]
  congr 2
  ext θ
  simp only [mem_filter, mem_univ, true_and]
  exact relKer_eq_map_iff T W θ N U

open Classical Matrix in
/-- **The Krylov preservation law.**  For a subspace `W` of `F_q^n`, the number of seeds `s`
for which the sketch `O_m(Z, s)` is injective on `W` is
`∑_{V ≤ W} μ(⊥, V) · q ^ (n − dim D_m(V))`, with `D_m(V)` the Krylov span of `V`. -/
theorem krylov_preservation_law {K : Type*} [Field K] [Fintype K] {n : ℕ}
    (Z : Matrix (Fin n) (Fin n) K) (m : ℕ) (W : Submodule K (Fin n → K)) :
    ((univ.filter fun s : Fin n → K => relKer (krylov Z m) s W ⊥ = ⊥).card : ℤ) =
      ∑ V : Submodule K W, mu ℤ ⊥ V *
        ((Nat.card K : ℤ) ^ (n - finrank K (krylovSpan Z m (V.map W.subtype)))) := by
  have h := kernel_law_rel (krylov Z m) W (⊥ : Submodule K (Fin m → K)) ⊥
  rw [Submodule.map_bot, Ici_bot] at h
  simp only [rho_krylov_subspace, Module.finrank_fin_fun] at h
  convert h

end Moebius

end Aard
