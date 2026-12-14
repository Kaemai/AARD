/-
Reusing one Toeplitz seed: Lemma 5 (solutions of a primitive relation), by a direct argument
that does not use Theorem 4.

Produced using Claude Mythos 5.2 (Anthropic) to execute and run the generator architecture built by
Kareem Ibrahem, within his AARD protocol (Arithmetic Abstraction and Relational Discovery).
-/
import ToeplitzPairs

open Polynomial

namespace Toeplitz

variable {F : Type*} [Field F] {m d : ℕ}

theorem coeffVec_toPoly {N : ℕ} (v : Fin N → F) : coeffVec N (toPoly v) = v := by
  funext i
  simp [coeffVec, coeff_toPoly, i.isLt]

theorem degree_sum_lt_of_forall {ι : Type*} (s : Finset ι) (f : ι → F[X]) (n : ℕ)
    (h : ∀ i ∈ s, (f i).degree < n) : (∑ i ∈ s, f i).degree < n := by
  rw [degree_lt_iff_coeff_zero]
  intro r hr
  rw [finset_sum_coeff]
  exact Finset.sum_eq_zero fun i hi =>
    coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (h i hi) (by exact_mod_cast hr))

/-- The map `u ↦ ∑ u_l a_l` on coefficient vectors, with values truncated to length `m + j`. -/
noncomputable def combMap (m j : ℕ) (a : Fin d → F[X]) :
    (Fin d → Fin m → F) →ₗ[F] (Fin (m + j) → F) where
  toFun u := coeffVec (m + j) (∑ l, toPoly (u l) * a l)
  map_add' u v := by
    funext i
    simp [coeffVec, toPoly_add, add_mul, Finset.sum_add_distrib]
  map_smul' c u := by
    funext i
    simp only [Pi.smul_apply, toPoly_smul, mul_assoc, ← Finset.mul_sum, coeffVec, coeff_C_mul,
      smul_eq_mul, RingHom.id_apply]

theorem degree_comb_lt {j : ℕ} (a : Fin d → F[X]) (hdeg : ∀ l, (a l).natDegree ≤ j)
    (u : Fin d → Fin m → F) : (∑ l, toPoly (u l) * a l).degree < ((m + j : ℕ) : WithBot ℕ) := by
  apply degree_sum_lt_of_forall
  intro l _
  apply degree_mul_lt (e := j) _ (hdeg l)
  rw [Nat.add_sub_cancel]
  exact degree_toPoly_lt (u l)

theorem combMap_eq_zero_iff {j : ℕ} (a : Fin d → F[X]) (hdeg : ∀ l, (a l).natDegree ≤ j)
    (u : Fin d → Fin m → F) : combMap m j a u = 0 ↔ ∑ l, toPoly (u l) * a l = 0 := by
  constructor
  · intro h
    have h2 := toPoly_coeffVec (degree_comb_lt a hdeg u)
    have h3 : coeffVec (m + j) (∑ l, toPoly (u l) * a l) = 0 := h
    rw [h3, toPoly_zero] at h2
    exact h2.symm
  · intro h
    show coeffVec (m + j) (∑ l, toPoly (u l) * a l) = 0
    rw [h]
    funext i
    simp [coeffVec]

/-- **Lemma 5, the key step.** If `∑ w_l a_l = 1`, all `a_l` have degree at most `j`, one of
them is nonzero of degree exactly `j`, and `j ≤ m`, then every polynomial of degree below
`m + j` is `∑ u_l a_l` with all `u_l` of degree below `m`. -/
theorem combMap_surjective {j : ℕ} (a : Fin d → F[X]) (w : Fin d → F[X])
    (hw : ∑ l, w l * a l = 1) (hdeg : ∀ l, (a l).natDegree ≤ j) (l₀ : Fin d)
    (hne : a l₀ ≠ 0) (hl₀ : (a l₀).natDegree = j) (hjm : j ≤ m) :
    Function.Surjective (combMap m j a) := by
  classical
  intro y
  set p := toPoly y with hp
  have hpdeg : p.degree < ((m + j : ℕ) : WithBot ℕ) := degree_toPoly_lt y
  set S1 := ∑ l ∈ Finset.univ.erase l₀, p * w l * a l with hS1
  set S2 := ∑ l ∈ Finset.univ.erase l₀, (p * w l) % a l₀ * a l with hS2
  set S3 := ∑ l ∈ Finset.univ.erase l₀, (p * w l) / a l₀ * a l with hS3
  have hsplit : p = p * w l₀ * a l₀ + S1 := by
    rw [hS1, Finset.add_sum_erase _ (fun l => p * w l * a l) (Finset.mem_univ l₀)]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, hw, mul_one]
  have hS : S1 = S2 + a l₀ * S3 := by
    rw [hS1, hS2, hS3, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := EuclideanDomain.mod_add_div (p * w l) (a l₀)
    linear_combination (-(a l)) * this
  set Z := p * w l₀ + S3 with hZ
  have hT : p - S2 = a l₀ * Z := by
    rw [hZ]
    linear_combination hsplit + hS
  -- degree bounds
  have hmod : ∀ l, ((p * w l) % a l₀).degree < (m : WithBot ℕ) := by
    intro l
    have h1 : ((p * w l) % a l₀).degree < (a l₀).degree := EuclideanDomain.mod_lt _ hne
    have h2 : (a l₀).degree ≤ (m : WithBot ℕ) :=
      le_trans degree_le_natDegree (by exact_mod_cast (hl₀ ▸ hjm))
    exact lt_of_lt_of_le h1 h2
  have hS2deg : S2.degree < ((m + j : ℕ) : WithBot ℕ) := by
    apply degree_sum_lt_of_forall
    intro l _
    apply degree_mul_lt (e := j) _ (hdeg l)
    rw [Nat.add_sub_cancel]
    exact hmod l
  have hZdeg : Z.degree < (m : WithBot ℕ) := by
    by_cases hZ0 : Z = 0
    · rw [hZ0, degree_zero]
      exact WithBot.bot_lt_coe m
    · apply degree_lt_of_natDegree_lt
      have hTne : p - S2 ≠ 0 := by
        rw [hT]
        exact mul_ne_zero hne hZ0
      have hTdeg : (p - S2).degree < ((m + j : ℕ) : WithBot ℕ) :=
        lt_of_le_of_lt (degree_sub_le p S2) (max_lt hpdeg hS2deg)
      have h1 : (p - S2).natDegree < m + j := (natDegree_lt_iff_degree_lt hTne).mpr hTdeg
      rw [hT, natDegree_mul hne hZ0, hl₀] at h1
      omega
  -- the solution
  refine ⟨fun l => coeffVec m (if l = l₀ then Z else (p * w l) % a l₀), ?_⟩
  show coeffVec (m + j) (∑ l, toPoly (coeffVec m (if l = l₀ then Z else (p * w l) % a l₀)) * a l) = y
  have hv : ∀ l, toPoly (coeffVec m (if l = l₀ then Z else (p * w l) % a l₀)) =
      if l = l₀ then Z else (p * w l) % a l₀ := by
    intro l
    apply toPoly_coeffVec
    split_ifs
    · exact hZdeg
    · exact hmod l
  simp_rw [hv]
  have hsum : ∑ l, (if l = l₀ then Z else (p * w l) % a l₀) * a l = p := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l₀), if_pos rfl]
    have : ∑ l ∈ Finset.univ.erase l₀, (if l = l₀ then Z else (p * w l) % a l₀) * a l = S2 := by
      rw [hS2]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [if_neg (Finset.ne_of_mem_erase hl)]
    rw [this]
    linear_combination -hT
  rw [hsum, hp, coeffVec_toPoly]

section Count

variable [Fintype F]

/-- **Lemma 5**, multiplicative form: (number of solutions) `· q ^ (m + j) = q ^ (d m)`. -/
theorem card_solutions_mul {j : ℕ} (a : Fin d → F[X]) (w : Fin d → F[X])
    (hw : ∑ l, w l * a l = 1) (hdeg : ∀ l, (a l).natDegree ≤ j) (l₀ : Fin d)
    (hne : a l₀ ≠ 0) (hl₀ : (a l₀).natDegree = j) (hjm : j ≤ m) :
    Nat.card {u : Fin d → Fin m → F // ∑ l, toPoly (u l) * a l = 0} * Nat.card F ^ (m + j) =
      Nat.card F ^ (d * m) := by
  have hsurj := combMap_surjective a w hw hdeg l₀ hne hl₀ hjm
  have hker : Nat.card (LinearMap.ker (combMap m j a)) =
      Nat.card {u : Fin d → Fin m → F // ∑ l, toPoly (u l) * a l = 0} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun u => by
      rw [LinearMap.mem_ker, combMap_eq_zero_iff a hdeg])
  have hmul := natCard_ker_mul_range (combMap m j a)
  have hrange : Nat.card (LinearMap.range (combMap m j a)) = Nat.card F ^ (m + j) := by
    rw [LinearMap.range_eq_top.mpr hsurj]
    rw [natCard_submodule, finrank_top, Module.finrank_fin_fun]
  have hdom : Nat.card (Fin d → Fin m → F) = Nat.card F ^ (d * m) := by
    rw [Nat.card_fun, natCard_fun_fin, Nat.card_eq_fintype_card (α := Fin d), Fintype.card_fin,
      ← pow_mul, Nat.mul_comm]
  rw [hrange, hdom, hker] at hmul
  exact hmul

/-- **Lemma 5.** Let `∑ w_l a_l = 1`, all `a_l` of degree at most `j`, one of them nonzero of
degree exactly `j`, and `j ≤ m`. Then the tuples `u` of polynomials of degree below `m` with
`∑ u_l a_l = 0` number `q ^ (d m - (m + j))`, that is `q ^ ((d - 1) m - j)`. -/
theorem card_solutions {j : ℕ} (a : Fin d → F[X]) (w : Fin d → F[X])
    (hw : ∑ l, w l * a l = 1) (hdeg : ∀ l, (a l).natDegree ≤ j) (l₀ : Fin d)
    (hne : a l₀ ≠ 0) (hl₀ : (a l₀).natDegree = j) (hjm : j ≤ m) :
    Nat.card {u : Fin d → Fin m → F // ∑ l, toPoly (u l) * a l = 0} =
      Nat.card F ^ (d * m - (m + j)) := by
  have hq : 0 < Nat.card F := Nat.card_pos
  have hq1 : 1 < Nat.card F := one_lt_natCard
  have hmul := card_solutions_mul a w hw hdeg l₀ hne hl₀ hjm
  have hle : m + j ≤ d * m := by
    have hle' : Nat.card F ^ (m + j) ≤ Nat.card F ^ (d * m) := by
      have hdvd : Nat.card F ^ (m + j) ∣ Nat.card F ^ (d * m) := Dvd.intro_left _ hmul
      exact Nat.le_of_dvd (pow_pos hq _) hdvd
    exact (Nat.pow_le_pow_iff_right hq1).mp hle'
  have hsplit : Nat.card F ^ (d * m) = Nat.card F ^ (d * m - (m + j)) * Nat.card F ^ (m + j) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hsplit] at hmul
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hq _) hmul

end Count

end Toeplitz
