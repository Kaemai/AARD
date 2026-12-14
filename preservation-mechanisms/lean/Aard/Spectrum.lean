/-
AARD mechanisms, addendum: statements suggested by the tensor reading of a linear family.
Produced using Claude to execute and run the generator architecture built by Kareem Ibrahem.

* `no_merged_invariant`  (R25): a function of the three cut ranks that is additive and
  multiplicative and takes the value 1 at (1,1,1) is one of the three coordinates.
* `stack_ker`            (R26): the kernel of a stack of maps is the intersection of the kernels.
* `recover_by_stacking`  (R26): if the maps of a family have no common kernel vector, then at most
  `dim W` of them already have none.
* `rank_le_hall`         (R24): rank T ≤ dim W - dim U + dim T(U) for every subspace U.
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Aard

/-- **No merged invariant.** `S` is a set of triples of natural numbers that contains `(1,1,1)` and the
wire triples `(a,a,1)`, `(a,1,a)`, `(1,a,a)` and is closed under componentwise addition. If `φ` is
additive and multiplicative on `S` and `φ (1,1,1) = 1`, then `φ` is one of the three coordinates on `S`. -/
theorem no_merged_invariant
    (S : ℕ → ℕ → ℕ → Prop) (φ : ℕ → ℕ → ℕ → ℤ)
    (hS1 : S 1 1 1)
    (hSp : ∀ a, 1 ≤ a → S a a 1) (hSq : ∀ a, 1 ≤ a → S a 1 a) (hSr : ∀ a, 1 ≤ a → S 1 a a)
    (hSadd : ∀ a b c a' b' c', S a b c → S a' b' c' → S (a + a') (b + b') (c + c'))
    (hadd : ∀ a b c a' b' c', S a b c → S a' b' c' →
      φ (a + a') (b + b') (c + c') = φ a b c + φ a' b' c')
    (hmul : ∀ a b c a' b' c', S a b c → S a' b' c' →
      φ (a * a') (b * b') (c * c') = φ a b c * φ a' b' c')
    (h1 : φ 1 1 1 = 1) :
    (∀ a b c, S a b c → φ a b c = a) ∨ (∀ a b c, S a b c → φ a b c = b) ∨
      (∀ a b c, S a b c → φ a b c = c) := by
  -- multiples of (1,1,1)
  have hu : ∀ m : ℕ, S (m + 1) (m + 1) (m + 1) ∧ φ (m + 1) (m + 1) (m + 1) = (m : ℤ) + 1 := by
    intro m
    induction m with
    | zero => exact ⟨hS1, by simpa using h1⟩
    | succ m ih =>
      refine ⟨hSadd _ _ _ _ _ _ ih.1 hS1, ?_⟩
      have h := hadd (m + 1) (m + 1) (m + 1) 1 1 1 ih.1 hS1
      rw [h, ih.2, h1]; push_cast; ring
  -- the three wires are affine in their dimension
  have hp : ∀ a : ℕ, φ (a + 1) (a + 1) 1 = 1 + (a : ℤ) * (φ 2 2 1 - 1) := by
    intro a
    induction a with
    | zero => simpa using h1
    | succ a ih =>
      have e1 : φ (a + 1 + 2) (a + 1 + 2) (1 + 1) = φ (a + 1) (a + 1) 1 + φ 2 2 1 :=
        hadd (a + 1) (a + 1) 1 2 2 1 (hSp _ (by omega)) (hSp 2 (by omega))
      have e2 : φ (a + 2 + 1) (a + 2 + 1) (1 + 1) = φ (a + 2) (a + 2) 1 + φ 1 1 1 :=
        hadd (a + 2) (a + 2) 1 1 1 1 (hSp _ (by omega)) hS1
      have e3 : a + 1 + 2 = a + 2 + 1 := by omega
      rw [e3] at e1
      have e4 : φ (a + 2) (a + 2) 1 = φ (a + 1) (a + 1) 1 + φ 2 2 1 - 1 := by
        rw [h1] at e2; linarith
      show φ (a + 1 + 1) (a + 1 + 1) 1 = 1 + ((a + 1 : ℕ) : ℤ) * (φ 2 2 1 - 1)
      rw [e4, ih]; push_cast; ring
  have hq : ∀ a : ℕ, φ (a + 1) 1 (a + 1) = 1 + (a : ℤ) * (φ 2 1 2 - 1) := by
    intro a
    induction a with
    | zero => simpa using h1
    | succ a ih =>
      have e1 : φ (a + 1 + 2) (1 + 1) (a + 1 + 2) = φ (a + 1) 1 (a + 1) + φ 2 1 2 :=
        hadd (a + 1) 1 (a + 1) 2 1 2 (hSq _ (by omega)) (hSq 2 (by omega))
      have e2 : φ (a + 2 + 1) (1 + 1) (a + 2 + 1) = φ (a + 2) 1 (a + 2) + φ 1 1 1 :=
        hadd (a + 2) 1 (a + 2) 1 1 1 (hSq _ (by omega)) hS1
      have e3 : a + 1 + 2 = a + 2 + 1 := by omega
      rw [e3] at e1
      have e4 : φ (a + 2) 1 (a + 2) = φ (a + 1) 1 (a + 1) + φ 2 1 2 - 1 := by
        rw [h1] at e2; linarith
      show φ (a + 1 + 1) 1 (a + 1 + 1) = 1 + ((a + 1 : ℕ) : ℤ) * (φ 2 1 2 - 1)
      rw [e4, ih]; push_cast; ring
  have hr : ∀ a : ℕ, φ 1 (a + 1) (a + 1) = 1 + (a : ℤ) * (φ 1 2 2 - 1) := by
    intro a
    induction a with
    | zero => simpa using h1
    | succ a ih =>
      have e1 : φ (1 + 1) (a + 1 + 2) (a + 1 + 2) = φ 1 (a + 1) (a + 1) + φ 1 2 2 :=
        hadd 1 (a + 1) (a + 1) 1 2 2 (hSr _ (by omega)) (hSr 2 (by omega))
      have e2 : φ (1 + 1) (a + 2 + 1) (a + 2 + 1) = φ 1 (a + 2) (a + 2) + φ 1 1 1 :=
        hadd 1 (a + 2) (a + 2) 1 1 1 (hSr _ (by omega)) hS1
      have e3 : a + 1 + 2 = a + 2 + 1 := by omega
      rw [e3] at e1
      have e4 : φ 1 (a + 2) (a + 2) = φ 1 (a + 1) (a + 1) + φ 1 2 2 - 1 := by
        rw [h1] at e2; linarith
      show φ 1 (a + 1 + 1) (a + 1 + 1) = 1 + ((a + 1 : ℕ) : ℤ) * (φ 1 2 2 - 1)
      rw [e4, ih]; push_cast; ring
  -- each slope is 0 or 1
  have c01 : ∀ x y : ℤ, y = 1 + 3 * x → y = (1 + x) * (1 + x) → x = 0 ∨ x = 1 := by
    intro x y hy hy2
    have : x * (x - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hc1 : φ 2 2 1 - 1 = 0 ∨ φ 2 2 1 - 1 = 1 := by
    have m := hmul 2 2 1 2 2 1 (hSp 2 (by omega)) (hSp 2 (by omega))
    have a3 := hp 3
    have m' : φ 4 4 1 = φ 2 2 1 * φ 2 2 1 := m
    have a3' : φ 4 4 1 = 1 + 3 * (φ 2 2 1 - 1) := by simpa using a3
    exact c01 _ _ a3' (by rw [m']; ring)
  have hc2 : φ 2 1 2 - 1 = 0 ∨ φ 2 1 2 - 1 = 1 := by
    have m := hmul 2 1 2 2 1 2 (hSq 2 (by omega)) (hSq 2 (by omega))
    have a3 := hq 3
    have m' : φ 4 1 4 = φ 2 1 2 * φ 2 1 2 := m
    have a3' : φ 4 1 4 = 1 + 3 * (φ 2 1 2 - 1) := by simpa using a3
    exact c01 _ _ a3' (by rw [m']; ring)
  have hc3 : φ 1 2 2 - 1 = 0 ∨ φ 1 2 2 - 1 = 1 := by
    have m := hmul 1 2 2 1 2 2 (hSr 2 (by omega)) (hSr 2 (by omega))
    have a3 := hr 3
    have m' : φ 1 4 4 = φ 1 2 2 * φ 1 2 2 := m
    have a3' : φ 1 4 4 = 1 + 3 * (φ 1 2 2 - 1) := by simpa using a3
    exact c01 _ _ a3' (by rw [m']; ring)
  -- the three slopes add up to 2, because (2,2,1) + (2,1,2) + (1,2,2) = (5,5,5)
  have hsum : (φ 2 2 1 - 1) + (φ 2 1 2 - 1) + (φ 1 2 2 - 1) = 2 := by
    have s1 := hSadd 2 2 1 2 1 2 (hSp 2 (by omega)) (hSq 2 (by omega))
    have e1 : φ (2 + 2) (2 + 1) (1 + 2) = φ 2 2 1 + φ 2 1 2 :=
      hadd 2 2 1 2 1 2 (hSp 2 (by omega)) (hSq 2 (by omega))
    have e2 : φ (2 + 2 + 1) (2 + 1 + 2) (1 + 2 + 2) = φ (2 + 2) (2 + 1) (1 + 2) + φ 1 2 2 :=
      hadd (2 + 2) (2 + 1) (1 + 2) 1 2 2 s1 (hSr 2 (by omega))
    have e3 : φ 5 5 5 = 5 := by simpa using (hu 4).2
    have e2' : φ 5 5 5 = φ (2 + 2) (2 + 1) (1 + 2) + φ 1 2 2 := e2
    linarith
  -- a general triple: x + (a+b+c+3)(1,1,1) = (a+b+1,a+b+1,1) + (a+c+1,1,a+c+1) + (1,b+c+1,b+c+1)
  have gen : ∀ a b c, S a b c → φ a b c =
      ((a : ℤ) + b) * (φ 2 2 1 - 1) + ((a : ℤ) + c) * (φ 2 1 2 - 1) + ((b : ℤ) + c) * (φ 1 2 2 - 1)
        - ((a : ℤ) + b + c) := by
    intro a b c hS
    have l := hadd a b c (a + b + c + 2 + 1) (a + b + c + 2 + 1) (a + b + c + 2 + 1) hS (hu (a + b + c + 2)).1
    have lu := (hu (a + b + c + 2)).2
    have s1 := hSadd (a + b + 1) (a + b + 1) 1 (a + c + 1) 1 (a + c + 1) (hSp _ (by omega)) (hSq _ (by omega))
    have r1 := hadd (a + b + 1) (a + b + 1) 1 (a + c + 1) 1 (a + c + 1) (hSp _ (by omega)) (hSq _ (by omega))
    have r2 := hadd (a + b + 1 + (a + c + 1)) (a + b + 1 + 1) (1 + (a + c + 1)) 1 (b + c + 1) (b + c + 1) s1
      (hSr _ (by omega))
    have ea : a + (a + b + c + 2 + 1) = a + b + 1 + (a + c + 1) + 1 := by omega
    have eb : b + (a + b + c + 2 + 1) = a + b + 1 + 1 + (b + c + 1) := by omega
    have ec : c + (a + b + c + 2 + 1) = 1 + (a + c + 1) + (b + c + 1) := by omega
    rw [ea, eb, ec] at l
    rw [l] at r2
    rw [r1, hp (a + b), hq (a + c), hr (b + c), lu] at r2
    push_cast at r2
    linarith
  rcases hc1 with h1' | h1' <;> rcases hc2 with h2' | h2' <;> rcases hc3 with h3' | h3'
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · right; right; intro a b c hS; rw [gen a b c hS, h1', h2', h3']; ring
  · exfalso; linarith
  · right; left; intro a b c hS; rw [gen a b c hS, h1', h2', h3']; ring
  · left; intro a b c hS; rw [gen a b c hS, h1', h2', h3']; ring
  · exfalso; linarith

variable {K W Y : Type*} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup Y] [Module K Y]

/-- **Stacking.** The kernel of the map `x ↦ (f i x)_i` is the intersection of the kernels. -/
theorem stack_ker {ι : Type*} (f : ι → W →ₗ[K] Y) :
    LinearMap.ker (LinearMap.pi f) = ⨅ i, LinearMap.ker (f i) :=
  LinearMap.ker_pi f

/-- **Recovery by stacking.** If the members of a family have no common nonzero kernel vector, then
some `dim W` of them (or fewer) already have none. -/
theorem recover_by_stacking [FiniteDimensional K W] {Θ : Type*} (f : Θ → W →ₗ[K] Y)
    (h : ⨅ θ, LinearMap.ker (f θ) = ⊥) :
    ∃ s : Finset Θ, s.card ≤ Module.finrank K W ∧ ⨅ θ ∈ s, LinearMap.ker (f θ) = ⊥ := by
  classical
  have key : ∀ n : ℕ, ∀ V : Submodule K W, Module.finrank K V = n →
      ∃ s : Finset Θ, s.card ≤ n ∧ V ⊓ ⨅ θ ∈ s, LinearMap.ker (f θ) = ⊥ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro V hV
      by_cases hVb : V = ⊥
      · exact ⟨∅, Nat.zero_le _, by simp [hVb]⟩
      · obtain ⟨x, hxV, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVb
        have hex : ∃ θ, f θ x ≠ 0 := by
          by_contra hcon
          have hall : ∀ θ, f θ x = 0 := fun θ => by_contra fun hne => hcon ⟨θ, hne⟩
          have hx : x ∈ ⨅ θ, LinearMap.ker (f θ) := by
            simp only [Submodule.mem_iInf, LinearMap.mem_ker]; exact hall
          rw [h] at hx
          exact hx0 ((Submodule.mem_bot K).mp hx)
        obtain ⟨θ, hθ⟩ := hex
        have hlt : V ⊓ LinearMap.ker (f θ) < V := by
          refine lt_of_le_of_ne inf_le_left ?_
          intro heq
          have hx' : x ∈ V ⊓ LinearMap.ker (f θ) := by rw [heq]; exact hxV
          exact hθ (LinearMap.mem_ker.mp hx'.2)
        have hfin : Module.finrank K ↥(V ⊓ LinearMap.ker (f θ)) < n :=
          hV ▸ Submodule.finrank_lt_finrank_of_lt hlt
        obtain ⟨s, hs, hbot⟩ := ih _ hfin (V ⊓ LinearMap.ker (f θ)) rfl
        refine ⟨insert θ s, ?_, ?_⟩
        · have hc := Finset.card_insert_le θ s
          omega
        · rw [Finset.iInf_insert, ← inf_assoc]; exact hbot
  obtain ⟨s, hs, hbot⟩ := key _ ⊤ rfl
  refine ⟨s, ?_, ?_⟩
  · simpa using hs
  · simpa using hbot

/-- **Hall bound.** For a linear map `T` on `W` and a subspace `U`:
`rank T + dim U ≤ dim T(U) + dim W`, that is, `rank T ≤ dim W - dim U + dim T(U)`. -/
theorem rank_le_hall [FiniteDimensional K W] (T : W →ₗ[K] Y) (U : Submodule K W) :
    Module.finrank K (LinearMap.range T) + Module.finrank K U
      ≤ Module.finrank K (U.map T) + Module.finrank K W := by
  obtain ⟨U', hU'⟩ := Submodule.exists_isCompl U
  have hsup : LinearMap.range T = U.map T ⊔ U'.map T := by
    rw [← Submodule.map_sup, hU'.sup_eq_top, Submodule.map_top]
  have h1 : Module.finrank K (LinearMap.range T)
      ≤ Module.finrank K (U.map T) + Module.finrank K (U'.map T) := by
    rw [hsup]; exact Submodule.finrank_add_le_finrank_add_finrank _ _
  have h2 : Module.finrank K (U'.map T) ≤ Module.finrank K U' := Submodule.finrank_map_le T U'
  have h3 : Module.finrank K U + Module.finrank K U' = Module.finrank K W :=
    Submodule.finrank_add_eq_of_isCompl hU'
  omega

end Aard
