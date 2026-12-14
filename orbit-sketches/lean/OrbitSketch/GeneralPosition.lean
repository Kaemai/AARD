/-
General position over a small field (Section 13 and Section 16 of the proof).

`K` is a finite field that contains the field `F` (in the application `K = F[t]/(g)` with `g`
irreducible, so that multiplication by `h ∈ K` is the matrix `M_h`).  `C` and `N` are `F`-subspaces
of `K`.  A nonzero `h` is *bad* for the pair if `h C ∩ N ≠ 0`.

* `card_generalPosition_pairs`: the identity behind Theorem 23, as a count of pairs.
* `generalPosition_bound`: Theorem 23, the bound `(q - 1) |bad| ≤ (|C| - 1)(|N| - 1)`.
* `generalPosition_lower`, `generalPosition_lower'`: the lower end of the range, Proposition 34 (i).
* `card_bad_of_line`: Proposition 34 (i), the exact count when `C` is a line.
* `nilpotent_blocks_bound`: Corollary 24 for an endomorphism `A` of `K`: the multipliers `h` for
  which `A ∘ (h ·)` has a nilpotent block of size above 1.
* `scattered_ratio_fixed`: the step of Proposition 34 (ii) that makes the pair `(L, N_θ)` extremal.
-/
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Ring

namespace OrbitSketch

/-- The nonzero elements of a finite additive group: one fewer than all. -/
theorem card_ne_zero {M : Type*} [AddGroup M] [Finite M] :
    Nat.card {x : M // x ≠ 0} = Nat.card M - 1 := by
  classical
  have := Fintype.ofFinite M
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]

section GeneralPosition

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [Finite K]

/-- The pairs `(h, ν)` with `h ≠ 0`, `ν ≠ 0`, `ν ∈ N` and `ν ∈ h C` correspond to the pairs of a
nonzero element of `C` and a nonzero element of `N`: `h` is the quotient. -/
noncomputable def generalPositionEquiv (C N : Submodule F K) :
    {p : K × K // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ∈ N ∧ ∃ c ∈ C, p.1 * c = p.2}
      ≃ {c : C // c ≠ 0} × {ν : N // ν ≠ 0} where
  toFun p :=
    (⟨⟨p.1.1⁻¹ * p.1.2, by
        obtain ⟨c, hc, hcp⟩ := p.2.2.2.2
        rw [← hcp, inv_mul_cancel_left₀ p.2.1]
        exact hc⟩, by
        intro h0
        have h1 : p.1.1⁻¹ * p.1.2 = 0 := congrArg Subtype.val h0
        rcases mul_eq_zero.mp h1 with h2 | h2
        · exact p.2.1 (inv_eq_zero.mp h2)
        · exact p.2.2.1 h2⟩,
     ⟨⟨p.1.2, p.2.2.2.1⟩, fun h0 => p.2.2.1 (congrArg Subtype.val h0)⟩)
  invFun x :=
    ⟨(x.2.1.1 * x.1.1.1⁻¹, x.2.1.1), by
      have hc : (x.1.1 : K) ≠ 0 := fun h => x.1.2 (Subtype.ext h)
      have hν : (x.2.1 : K) ≠ 0 := fun h => x.2.2 (Subtype.ext h)
      refine ⟨mul_ne_zero hν (inv_ne_zero hc), hν, x.2.1.2, x.1.1.1, x.1.1.2, ?_⟩
      simp only
      rw [mul_assoc, inv_mul_cancel₀ hc, mul_one]⟩
  left_inv p := by
    obtain ⟨⟨h, ν⟩, hh, hν, hN, c, hc, hcp⟩ := p
    apply Subtype.ext
    simp only [Prod.mk.injEq, and_true]
    rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel₀ hν, one_mul]
  right_inv x := by
    obtain ⟨⟨⟨c, hcC⟩, hc⟩, ⟨⟨ν, hνN⟩, hν⟩⟩ := x
    have hc' : c ≠ 0 := fun h => hc (Subtype.ext h)
    have hν' : ν ≠ 0 := fun h => hν (Subtype.ext h)
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      simp only
      rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel₀ hν', mul_one]
    · rfl

/-- **The identity of Theorem 23**, as a count: the pairs `(h, ν)` with `h ≠ 0` and `ν` a nonzero
element of `h C ∩ N` are `(|C| - 1)(|N| - 1)` in number.  Summed over `h`, the left side is
`∑_h (q ^ dim (h C ∩ N) - 1)`. -/
theorem card_generalPosition_pairs (C N : Submodule F K) :
    Nat.card {p : K × K // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ∈ N ∧ ∃ c ∈ C, p.1 * c = p.2}
      = (Nat.card C - 1) * (Nat.card N - 1) := by
  rw [Nat.card_congr (generalPositionEquiv C N), Nat.card_prod, card_ne_zero, card_ne_zero]

/-- **Theorem 23 (general position).**  The nonzero `h` with `h C ∩ N ≠ 0` satisfy
`(q - 1) · #{h} ≤ (|C| - 1)(|N| - 1)`, that is, at most `(q^a - 1)(q^b - 1)/(q - 1)` multipliers
fail for subspaces of dimensions `a` and `b`. -/
theorem generalPosition_bound [Finite F] (C N : Submodule F K) :
    (Nat.card F - 1) * Nat.card {h : K // h ≠ 0 ∧ ∃ c ∈ C, c ≠ 0 ∧ h * c ∈ N}
      ≤ (Nat.card C - 1) * (Nat.card N - 1) := by
  classical
  have hw : ∀ b : {h : K // h ≠ 0 ∧ ∃ c ∈ C, c ≠ 0 ∧ h * c ∈ N},
      ∃ c ∈ C, c ≠ 0 ∧ b.1 * c ∈ N := fun b => b.2.2
  choose w hwC hw0 hwN using hw
  have hu : ∀ u : Fˣ, algebraMap F K (u : F) ≠ 0 := fun u =>
    (map_ne_zero (algebraMap F K)).mpr u.ne_zero
  let g : Fˣ × {h : K // h ≠ 0 ∧ ∃ c ∈ C, c ≠ 0 ∧ h * c ∈ N} →
      {c : C // c ≠ 0} × {ν : N // ν ≠ 0} := fun p =>
    (⟨⟨(p.1 : F) • w p.2, C.smul_mem _ (hwC p.2)⟩, by
        intro h0
        have h1 : (p.1 : F) • w p.2 = 0 := congrArg Subtype.val h0
        rw [Algebra.smul_def] at h1
        rcases mul_eq_zero.mp h1 with h2 | h2
        · exact hu p.1 h2
        · exact hw0 p.2 h2⟩,
     ⟨⟨p.2.1 * ((p.1 : F) • w p.2), by
        rw [mul_smul_comm]
        exact N.smul_mem _ (hwN p.2)⟩, by
        intro h0
        have h1 : p.2.1 * ((p.1 : F) • w p.2) = 0 := congrArg Subtype.val h0
        rw [Algebra.smul_def] at h1
        rcases mul_eq_zero.mp h1 with h2 | h2
        · exact p.2.2.1 h2
        · rcases mul_eq_zero.mp h2 with h3 | h3
          · exact hu p.1 h3
          · exact hw0 p.2 h3⟩)
  have hg : Function.Injective g := by
    rintro ⟨u, b⟩ ⟨u', b'⟩ h
    have h1 : (u : F) • w b = (u' : F) • w b' :=
      congrArg (fun x => ((x.1.1 : C) : K)) h
    have h2 : b.1 * ((u : F) • w b) = b'.1 * ((u' : F) • w b') :=
      congrArg (fun x => ((x.2.1 : N) : K)) h
    have hne : (u : F) • w b ≠ 0 := by
      rw [Algebra.smul_def]
      exact mul_ne_zero (hu u) (hw0 b)
    have hb : b = b' := by
      apply Subtype.ext
      rw [← h1] at h2
      exact mul_right_cancel₀ hne h2
    subst hb
    have hu' : u = u' := by
      apply Units.ext
      rw [Algebra.smul_def, Algebra.smul_def] at h1
      exact (algebraMap F K).injective (mul_right_cancel₀ (hw0 b) h1)
    rw [hu']
  have hcard := Nat.card_le_card_of_injective g hg
  rw [Nat.card_prod, Nat.card_prod, card_ne_zero, card_ne_zero, Nat.card_units] at hcard
  exact hcard

/-- The lower end (Proposition 34 (i)): `(|C| - 1)(|N| - 1) ≤ #{h} · (|N| - 1)`. -/
theorem generalPosition_lower (C N : Submodule F K) :
    (Nat.card C - 1) * (Nat.card N - 1)
      ≤ Nat.card {h : K // h ≠ 0 ∧ ∃ c ∈ C, c ≠ 0 ∧ h * c ∈ N} * (Nat.card N - 1) := by
  classical
  let g : {c : C // c ≠ 0} × {ν : N // ν ≠ 0} →
      {h : K // h ≠ 0 ∧ ∃ c ∈ C, c ≠ 0 ∧ h * c ∈ N} × {ν : N // ν ≠ 0} := fun x =>
    (⟨x.2.1.1 * x.1.1.1⁻¹, by
        have hc : (x.1.1 : K) ≠ 0 := fun h => x.1.2 (Subtype.ext h)
        have hν : (x.2.1 : K) ≠ 0 := fun h => x.2.2 (Subtype.ext h)
        refine ⟨mul_ne_zero hν (inv_ne_zero hc), x.1.1.1, x.1.1.2, hc, ?_⟩
        rw [mul_assoc, inv_mul_cancel₀ hc, mul_one]
        exact x.2.1.2⟩, x.2)
  have hg : Function.Injective g := by
    rintro ⟨⟨⟨c, hcC⟩, hc⟩, ν⟩ ⟨⟨⟨c', hcC'⟩, hc'⟩, ν'⟩ h
    have hν : ν = ν' := congrArg Prod.snd h
    subst hν
    have h1 : (ν.1 : K) * c⁻¹ = (ν.1 : K) * c'⁻¹ := congrArg (fun x => (x.1.1 : K)) h
    have hν0 : (ν.1 : K) ≠ 0 := fun h => ν.2 (Subtype.ext h)
    have h2 : c⁻¹ = c'⁻¹ := mul_left_cancel₀ hν0 h1
    have h3 : c = c' := inv_injective h2
    subst h3
    rfl
  have hcard := Nat.card_le_card_of_injective g hg
  rw [Nat.card_prod, Nat.card_prod, card_ne_zero, card_ne_zero] at hcard
  exact hcard

/-- The lower end with the roles exchanged: `(|C| - 1)(|N| - 1) ≤ #{h} · (|C| - 1)`. -/
theorem generalPosition_lower' (C N : Submodule F K) :
    (Nat.card C - 1) * (Nat.card N - 1)
      ≤ Nat.card {h : K // h ≠ 0 ∧ ∃ c ∈ C, c ≠ 0 ∧ h * c ∈ N} * (Nat.card C - 1) := by
  classical
  let g : {c : C // c ≠ 0} × {ν : N // ν ≠ 0} →
      {h : K // h ≠ 0 ∧ ∃ c ∈ C, c ≠ 0 ∧ h * c ∈ N} × {c : C // c ≠ 0} := fun x =>
    (⟨x.2.1.1 * x.1.1.1⁻¹, by
        have hc : (x.1.1 : K) ≠ 0 := fun h => x.1.2 (Subtype.ext h)
        have hν : (x.2.1 : K) ≠ 0 := fun h => x.2.2 (Subtype.ext h)
        refine ⟨mul_ne_zero hν (inv_ne_zero hc), x.1.1.1, x.1.1.2, hc, ?_⟩
        rw [mul_assoc, inv_mul_cancel₀ hc, mul_one]
        exact x.2.1.2⟩, x.1)
  have hg : Function.Injective g := by
    rintro ⟨c, ⟨⟨ν, hνN⟩, hν⟩⟩ ⟨c', ⟨⟨ν', hνN'⟩, hν'⟩⟩ h
    have hc : c = c' := congrArg Prod.snd h
    subst hc
    have h1 : ν * (c.1 : K)⁻¹ = ν' * (c.1 : K)⁻¹ := congrArg (fun x => (x.1.1 : K)) h
    have hc0 : (c.1 : K) ≠ 0 := fun h => c.2 (Subtype.ext h)
    have h2 : ν = ν' := mul_right_cancel₀ (inv_ne_zero hc0) h1
    subst h2
    rfl
  have hcard := Nat.card_le_card_of_injective g hg
  rw [Nat.card_prod, Nat.card_prod, card_ne_zero, card_ne_zero] at hcard
  exact hcard

/-- **Proposition 34 (i), the exact count.**  If `C` is a line (`|C| = q`), exactly `|N| - 1`
multipliers fail: for a matrix of rank `1` or `n - 1` this is `q^(n-1) - 1`. -/
theorem card_bad_of_line [Finite F] (C N : Submodule F K) (hC : Nat.card C = Nat.card F) :
    Nat.card {h : K // h ≠ 0 ∧ ∃ c ∈ C, c ≠ 0 ∧ h * c ∈ N} = Nat.card N - 1 := by
  have hq : 0 < Nat.card F - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
  have h1 := generalPosition_bound C N
  have h2 := generalPosition_lower' C N
  rw [hC] at h1 h2
  apply le_antisymm
  · exact Nat.le_of_mul_le_mul_left h1 hq
  · rw [mul_comm (Nat.card F - 1)] at h2
    exact Nat.le_of_mul_le_mul_right h2 hq

omit [Finite K] in
/-- For an endomorphism `A` of `K` and `h ≠ 0`, the map `x ↦ A (h x)` has a kernel that meets its
range exactly when `h c` lies in the kernel of `A` for some nonzero `c` in the range of `A`. -/
theorem not_disjoint_ker_range_mul_iff (A : K →ₗ[F] K) {h : K} (hh : h ≠ 0) :
    ¬ Disjoint (LinearMap.ker (A ∘ₗ LinearMap.mulLeft F h))
        (LinearMap.range (A ∘ₗ LinearMap.mulLeft F h))
      ↔ ∃ c ∈ LinearMap.range A, c ≠ 0 ∧ h * c ∈ LinearMap.ker A := by
  have hsurj : Function.Surjective (LinearMap.mulLeft F h) := fun y =>
    ⟨h⁻¹ * y, by simp [mul_inv_cancel_left₀ hh]⟩
  have hrange : LinearMap.range (A ∘ₗ LinearMap.mulLeft F h) = LinearMap.range A :=
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj)
  rw [hrange, Submodule.disjoint_def]
  constructor
  · intro hnot
    by_contra hex
    apply hnot
    intro x hxk hxr
    by_contra hx0
    exact hex ⟨x, hxr, hx0, by simpa using hxk⟩
  · rintro ⟨c, hcr, hc0, hck⟩ hdis
    exact hc0 (hdis c (by simpa using hck) hcr)

/-- **Corollary 24 (no nilpotent blocks).**  Let `A` be an `F`-linear endomorphism of `K`.  The
nonzero `h` for which the kernel of `x ↦ A (h x)` meets its range (that is, for which `A M_h` has a
nilpotent Jordan block of size above 1) satisfy `(q - 1) · #{h} ≤ (|range A| - 1)(|ker A| - 1)`. -/
theorem nilpotent_blocks_bound [Finite F] (A : K →ₗ[F] K) :
    (Nat.card F - 1) * Nat.card {h : K // h ≠ 0 ∧
        ¬ Disjoint (LinearMap.ker (A ∘ₗ LinearMap.mulLeft F h))
          (LinearMap.range (A ∘ₗ LinearMap.mulLeft F h))}
      ≤ (Nat.card (LinearMap.range A) - 1) * (Nat.card (LinearMap.ker A) - 1) := by
  have he : {h : K // h ≠ 0 ∧
        ¬ Disjoint (LinearMap.ker (A ∘ₗ LinearMap.mulLeft F h))
          (LinearMap.range (A ∘ₗ LinearMap.mulLeft F h))}
      ≃ {h : K // h ≠ 0 ∧ ∃ c ∈ LinearMap.range A, c ≠ 0 ∧ h * c ∈ LinearMap.ker A} :=
    Equiv.subtypeEquivRight fun h => by
      constructor
      · rintro ⟨h0, hd⟩
        exact ⟨h0, (not_disjoint_ker_range_mul_iff A h0).mp hd⟩
      · rintro ⟨h0, hd⟩
        exact ⟨h0, (not_disjoint_ker_range_mul_iff A h0).mpr hd⟩
  rw [Nat.card_congr he]
  exact generalPosition_bound (LinearMap.range A) (LinearMap.ker A)

end GeneralPosition

/-- The kernel of a linear endomorphism meets its range only in `0` exactly when the kernel of its
square is the kernel of the map: no nilpotent Jordan block of size above 1. -/
theorem disjoint_ker_range_iff_ker_sq {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (f : V →ₗ[F] V) :
    Disjoint (LinearMap.ker f) (LinearMap.range f) ↔ LinearMap.ker (f ∘ₗ f) = LinearMap.ker f := by
  rw [Submodule.disjoint_def]
  constructor
  · intro h
    apply le_antisymm
    · intro x hx
      have h1 : f (f x) = 0 := by simpa using hx
      have h2 : f x = 0 := h (f x) (by simpa using h1) ⟨x, rfl⟩
      simpa using h2
    · intro x hx
      have h1 : f x = 0 := by simpa using hx
      simp [h1]
  · intro h x hxk hxr
    obtain ⟨y, rfl⟩ := hxr
    have h1 : y ∈ LinearMap.ker (f ∘ₗ f) := by simpa using hxk
    rw [h] at h1
    simpa using h1

/-- **The step of Proposition 34 (ii).**  Let `L` be a subfield of `K` and `θ ∉ L`.  If two elements
`x + θ x^q` and `y + θ y^q` with `x, y ∈ L`, `x ≠ 0`, differ by a factor `λ ∈ L`, then `λ^q = λ`.
With `q = |F|` this says that `λ` lies in `F`: every nonzero intersection `h L ∩ N_θ` is a line, so
the pair `(L, N_θ)` attains the bound of Theorem 23. -/
theorem scattered_ratio_fixed {K : Type*} [Field K] (L : Subfield K) {θ : K} (hθ : θ ∉ L) (q : ℕ)
    {x y l : K} (hx : x ∈ L) (hy : y ∈ L) (hl : l ∈ L) (hx0 : x ≠ 0)
    (h : y + θ * y ^ q = l * (x + θ * x ^ q)) : l ^ q = l := by
  have hb : y ^ q - l * x ^ q = 0 := by
    by_contra hb0
    have hbL : y ^ q - l * x ^ q ∈ L := L.sub_mem (L.pow_mem hy q) (L.mul_mem hl (L.pow_mem hx q))
    have haL : y - l * x ∈ L := L.sub_mem hy (L.mul_mem hl hx)
    have h1 : θ * (y ^ q - l * x ^ q) = -(y - l * x) := by
      have h2 : (y - l * x) + θ * (y ^ q - l * x ^ q) = 0 := by
        have h3 : (y - l * x) + θ * (y ^ q - l * x ^ q)
            = (y + θ * y ^ q) - l * (x + θ * x ^ q) := by ring
        rw [h3, h, sub_self]
      exact eq_neg_of_add_eq_zero_right h2
    have h4 : θ = -(y - l * x) * (y ^ q - l * x ^ q)⁻¹ := by
      rw [← h1, mul_assoc, mul_inv_cancel₀ hb0, mul_one]
    apply hθ
    rw [h4]
    exact L.mul_mem (L.neg_mem haL) (L.inv_mem hbL)
  have ha : y - l * x = 0 := by
    have h3 : (y - l * x) + θ * (y ^ q - l * x ^ q)
        = (y + θ * y ^ q) - l * (x + θ * x ^ q) := by ring
    rw [hb, mul_zero, add_zero, h, sub_self] at h3
    exact h3
  have hy' : y = l * x := sub_eq_zero.mp ha
  rw [hy', mul_pow] at hb
  have h5 : (l ^ q - l) * x ^ q = 0 := by
    have h6 : (l ^ q - l) * x ^ q = l ^ q * x ^ q - l * x ^ q := by ring
    rw [h6, hb]
  rcases mul_eq_zero.mp h5 with h7 | h7
  · exact sub_eq_zero.mp h7
  · exact absurd (pow_eq_zero_iff (M₀ := K) (by
      rintro rfl
      simp at h7) |>.mp h7) hx0

end OrbitSketch
