import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Linarith
import Aard.Counting

/-
AARD mechanisms, addendum: the two mechanisms that had no formal anchor of their own.
Produced using Claude to execute and run the generator architecture built by Kareem Ibrahem.

Generic position (mechanism 3).  Once the failure polynomial of a subspace is known to be nonzero, the count of
failing parameters is a statement about the zeros of a polynomial.  `generic_fail_count` is the Schwartz-Zippel lemma
of the library in the form of a count: a nonzero polynomial of total degree `d` in `n` variables vanishes at no more
than `d |S|^(n-1)` points of `S^n`.  `curve_fail_count` and `exists_good_on_curve` are the case of one parameter, for
seeds on a curve and for families with one parameter.  `nonzero_roots_le_width` bounds the nonzero roots by the width
of the support, the difference between the largest and the smallest exponent; it is the count behind R54, where the
exponents are the weights of the bases of a subspace.

Symmetry (mechanism 4).  `conservation_floor` is the averaging step of every conservation law: if each parameter is
good for no more than `g` of the objects in a set, some object has no more than the proportion `g / |set|` of good
parameters.  A parameter listed several times stands for a distribution with rational weights.
-/

open Finset

namespace Aard

/-- The Schwartz-Zippel lemma as a count: a nonzero polynomial of total degree `d` vanishes at no more than
`d |S|^(n-1)` of the `|S|^n` points of `S^n`. -/
theorem generic_fail_count {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R] {n : ℕ}
    {p : MvPolynomial (Fin n) R} (hp : p ≠ 0) (S : Finset R) :
    #{f ∈ Fintype.piFinset fun _ : Fin n => S | MvPolynomial.eval f p = 0} * #S ≤ p.totalDegree * #S ^ n := by
  rcases Nat.eq_zero_or_pos (#S) with h0 | hpos
  · simp [h0]
  have h := MvPolynomial.schwartz_zippel_totalDegree hp S
  have hS : (0 : ℚ≥0) < (#S : ℚ≥0) := by exact_mod_cast hpos
  have hSn : (0 : ℚ≥0) < (#S : ℚ≥0) ^ n := pow_pos hS n
  rw [div_le_div_iff₀ hSn hS] at h
  exact_mod_cast h

/-- One parameter: a nonzero polynomial of degree `d` vanishes at no more than `d` points of any finite set. -/
theorem curve_fail_count {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R] {p : Polynomial R} (hp : p ≠ 0)
    (T : Finset R) : #{a ∈ T | p.eval a = 0} ≤ p.natDegree := by
  have hsub : {a ∈ T | p.eval a = 0} ⊆ p.roots.toFinset := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact ha.2
  calc #{a ∈ T | p.eval a = 0} ≤ #p.roots.toFinset := Finset.card_le_card hsub
    _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p

/-- A set of parameters larger than the degree contains a good one. -/
theorem exists_good_on_curve {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R] {p : Polynomial R} (hp : p ≠ 0)
    (T : Finset R) (hT : p.natDegree < #T) : ∃ a ∈ T, p.eval a ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h1 : #{a ∈ T | p.eval a = 0} = #T := by
    congr 1
    exact Finset.filter_true_of_mem hcon
  have h2 := curve_fail_count hp T
  omega

/-- The nonzero roots of a nonzero polynomial are no more than the width of its support: the difference between its
degree and the exponent of its lowest term. -/
theorem nonzero_roots_le_width {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R] {p : Polynomial R}
    (hp : p ≠ 0) (T : Finset R) :
    #{a ∈ T | a ≠ 0 ∧ p.eval a = 0} ≤ p.natDegree - p.natTrailingDegree := by
  obtain ⟨r, hr⟩ : Polynomial.X ^ p.natTrailingDegree ∣ p :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hp (by simpa using hr)
  have hdeg : p.natDegree = p.natTrailingDegree + r.natDegree := by
    conv_lhs => rw [hr]
    rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hr0, Polynomial.natDegree_X_pow]
  have hsub : {a ∈ T | a ≠ 0 ∧ p.eval a = 0} ⊆ {a ∈ T | r.eval a = 0} := by
    intro a ha
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨ha.1, ?_⟩
    have h := ha.2.2
    rw [hr, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h
    rcases mul_eq_zero.mp h with h | h
    · exact absurd (eq_zero_of_pow_eq_zero h) ha.2.1
    · exact h
  calc #{a ∈ T | a ≠ 0 ∧ p.eval a = 0} ≤ #{a ∈ T | r.eval a = 0} := Finset.card_le_card hsub
    _ ≤ r.natDegree := curve_fail_count hr0 T
    _ = p.natDegree - p.natTrailingDegree := by omega

/-- The averaging step of a conservation law. If every parameter is good for no more than `g` of the objects of a
nonempty set `Ws`, then for some object the good parameters are no more than the proportion `g / |Ws|` of all. -/
theorem conservation_floor {Θ X : Type*} [Fintype Θ] (Ws : Finset X) (hWs : Ws.Nonempty)
    (good : Θ → X → Prop) [∀ θ W, Decidable (good θ W)] (g : ℕ)
    (h : ∀ θ, #(Ws.filter fun W => good θ W) ≤ g) :
    ∃ W ∈ Ws, #(univ.filter fun θ => good θ W) * #Ws ≤ g * Fintype.card Θ := by
  by_contra hcon
  push Not at hcon
  have h1 : ∑ _W ∈ Ws, g * Fintype.card Θ < ∑ W ∈ Ws, #(univ.filter fun θ => good θ W) * #Ws :=
    Finset.sum_lt_sum_of_nonempty hWs hcon
  have h2 : ∑ W ∈ Ws, #(univ.filter fun θ => good θ W) = ∑ θ : Θ, #(Ws.filter fun W => good θ W) :=
    (first_moment_exchange Ws good).symm
  have h3 : ∑ θ : Θ, #(Ws.filter fun W => good θ W) ≤ Fintype.card Θ * g := by
    calc ∑ θ : Θ, #(Ws.filter fun W => good θ W) ≤ ∑ _θ : Θ, g := Finset.sum_le_sum fun θ _ => h θ
      _ = Fintype.card Θ * g := by simp [Finset.card_univ]
  rw [Finset.sum_const, smul_eq_mul] at h1
  rw [show ∑ W ∈ Ws, #(univ.filter fun θ => good θ W) * #Ws
      = (∑ W ∈ Ws, #(univ.filter fun θ => good θ W)) * #Ws from (Finset.sum_mul _ _ _).symm, h2] at h1
  nlinarith [Nat.mul_le_mul_right (#Ws) h3]

end Aard
