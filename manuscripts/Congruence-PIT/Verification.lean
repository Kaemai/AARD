import Statement

namespace TwoEnd

variable {V R : Type} {ok test : Form V R → Bool}
variable {B D : Form V R} {l r : List (Layer V)}

private theorem forward_append (l r : List (Layer V)) (x : V) :
    forward (l ++ r) x = forward r (forward l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => exact ih (a.apply x)

private theorem left_iff (z : R) (B : Form V R) (a : Layer V) (h : a.canLeft = true)
    (fs : List (Layer V)) :
    vanishes z B (a :: fs) ↔ vanishes z (fromLeft a B) fs := by
  constructor
  · intro hz x
    have hx := hz (a.undo x)
    rw [forward, a.applyUndo h] at hx
    exact hx
  · intro hz x
    have hx := hz (a.apply x)
    rw [fromLeft, a.undoApply h] at hx
    exact hx

private theorem right_iff (z : R) (B : Form V R) (a : Layer V)
    (fs : List (Layer V)) :
    vanishes z B (fs ++ [a]) ↔ vanishes z (fromRight a B) fs := by
  simp only [vanishes, forward_append, forward, fromRight]

/-- The state has an explicit expression and a completed path tests exactly
the original diagonal identity. A right step needs no inverse. -/
theorem transport (z : R) (p : Moves ok B l r D) :
    (D = fun x y => B (backward l x) (forward r y)) ∧
    (vanishes z B (l ++ r) ↔ ∀ x, D x x = z) := by
  induction p with
  | stop h => exact ⟨rfl, Iff.rfl⟩
  | @left B D a l r h ha p ih =>
    exact ⟨ih.1, (left_iff z B a ha (l ++ r)).trans ih.2⟩
  | @right B D a l r h p ih =>
    constructor
    · simpa only [forward_append, forward, fromRight] using ih.1
    · rw [← List.append_assoc]
      exact (right_iff z B a (l ++ r)).trans ih.2

private theorem start_ok (p : Moves ok B l r D) : ok B = true := by
  cases p <;> assumption

private theorem finish_ok (p : Moves ok B l r D) : ok D = true := by
  induction p <;> assumption

private theorem feasible_cons (a d : Layer V) (h : a :: l = r ++ [d]) :
    feasible ok B (a :: l) ↔ ok B = true ∧
      ((a.canLeft = true ∧ feasible ok (fromLeft a B) l) ∨
       feasible ok (fromRight d B) r) := by
  constructor
  · rintro ⟨l',r',D',e,p⟩
    refine ⟨start_ok p, ?_⟩
    cases p with
    | stop => cases e
    | @left B D b t s okB hb hp =>
      rw [List.cons_append] at e
      obtain ⟨rfl,hl⟩ := List.cons.inj e
      exact Or.inl ⟨hb, _, _, _, hl, hp⟩
    | @right B D b t s okB hp =>
      rw [← List.append_assoc] at e
      have he := h.symm.trans e
      have hr := List.append_inj_left' he rfl
      obtain ⟨rfl,_⟩ := List.cons.inj (List.append_inj_right' he rfl)
      exact Or.inr ⟨_, _, _, hr, hp⟩
  · rintro ⟨okB, (⟨ha, t, s, D, hl, hp⟩ | ⟨t, s, D, hr, hp⟩)⟩
    · exact ⟨a :: t, s, D, by rw [hl, List.cons_append], .left okB ha hp⟩
    · exact ⟨t, s ++ [d], D, by rw [h, hr, List.append_assoc], .right okB hp⟩

private def Outcome (ok test : Form V R → Bool) (B : Form V R)
    (fs : List (Layer V)) : Option Bool → Prop
  | none => ¬ feasible ok B fs
  | some b => ∃ l r D, fs = l ++ r ∧ Moves ok B l r D ∧ b = test D

private theorem outcome_nil (n : Nat) (B : Form V R) :
    Outcome ok test B [] (search ok test n B []) := by
  rw [search.eq_1]
  split
  · exact ⟨[], [], B, rfl, .stop ‹_›, rfl⟩
  · intro h
    obtain ⟨l,r,D,_,p⟩ := h
    exact ‹ok B ≠ true› (start_ok p)

private theorem outcome (n : Nat) (B : Form V R) (fs : List (Layer V))
    (hlen : fs.length = n) : Outcome ok test B fs (search ok test n B fs) := by
  induction n generalizing B fs with
  | zero =>
    have he : fs = [] := List.length_eq_zero_iff.mp hlen
    rw [he]
    exact outcome_nil _ _
  | succ n ih =>
    cases fs with
    | nil => exact outcome_nil _ _
    | cons a l =>
      let d := (a :: l).getLast (by simp)
      let r := (a :: l).dropLast
      have h : a :: l = r ++ [d] := (List.dropLast_concat_getLast (by simp)).symm
      have hl : l.length = n := Nat.succ.inj hlen
      have hr : r.length = n := by rw [show r = (a :: l).dropLast from rfl,
        List.length_dropLast, hlen, Nat.add_sub_cancel]
      rw [search.eq_3]
      by_cases okB : ok B = true
      · rw [if_pos okB]
        have rightBranch (hf : ¬ (a.canLeft = true ∧ feasible ok (fromLeft a B) l)) :
            Outcome ok test B (a :: l) (search ok test n (fromRight d B) r) := by
          have ihR := ih (fromRight d B) r hr
          cases e : search ok test n (fromRight d B) r with
          | none =>
            rw [e] at ihR
            rw [Outcome, feasible_cons a d h]
            intro ht
            exact ihR (ht.2.resolve_left hf)
          | some b =>
            rw [e] at ihR
            obtain ⟨t,s,D,he,p,eb⟩ := ihR
            exact ⟨t, s ++ [d], D, by rw [h, he, List.append_assoc], .right okB p, eb⟩
        by_cases ha : a.canLeft = true
        · simp only [ha, if_true]
          have ihL := ih (fromLeft a B) l hl
          cases e : search ok test n (fromLeft a B) l with
          | none =>
            rw [e] at ihL
            exact rightBranch (fun hh => ihL hh.2)
          | some b =>
            rw [e] at ihL
            obtain ⟨t,s,D,he,p,eb⟩ := ihL
            exact ⟨a :: t, s, D, by rw [he, List.cons_append], .left okB ha p, eb⟩
        · simp only [ha, if_false]
          exact rightBranch (fun hh => ha hh.1)
      · rw [if_neg okB, Outcome, feasible_cons a d h]
        exact fun ht => okB ht.1

theorem generic_search : SearchCorrectness := by
  intro V R z ok test spec
  refine ⟨fun _ _ _ _ p => transport z p, ?_⟩
  intro B fs
  have hs := outcome (ok := ok) (test := test) fs.length B fs rfl
  cases e : search ok test fs.length B fs with
  | none =>
    rw [e] at hs
    exact ⟨iff_of_true rfl hs, by simp⟩
  | some b =>
    rw [e] at hs
    obtain ⟨l,r,D,he,p,eb⟩ := hs
    have hf : feasible ok B fs := ⟨l,r,D,he,p⟩
    refine ⟨by simp [hf], ?_⟩
    intro b' hb
    have hbb := Option.some.inj hb
    rw [← hbb, eb, he]
    exact (spec D (finish_ok p)).trans (transport z p).2.symm

open Matrix
variable {n : Nat} [CommRing R]

private theorem entries_form (A : Mat n R) : entries (form A) = A := by
  ext i j
  simp only [entries, form, single_dotProduct, one_mul, mulVec, dotProduct_single, mul_one]

/-- The proof pairs strictly upper and lower positions. It never divides by two. -/
theorem diagonal_test [DecidableEq R] (A : Mat n R) :
    alternating (form A) = true ↔ ∀ x, form A x x = 0 := by
  rw [alternating, decide_eq_true_eq, entries_form]
  constructor
  · intro ha x
    let T (i j : Fin n) := if i < j then x i * (A i j * x j) else 0
    have hs (i j : Fin n) : x i * (A i j * x j) = T i j - T j i := by
      rcases lt_trichotomy i j with lt | eq | gt
      · simp [T, lt, not_lt_of_ge lt.le]
      · subst j
        simp [T, (ha i).1]
      · have hneg := eq_neg_of_add_eq_zero_left ((ha i).2 j)
        simp only [T, if_pos gt, if_neg (not_lt_of_ge gt.le), zero_sub, hneg,
          neg_mul, mul_neg]
        congr 1
        ac_rfl
    simp only [form, dotProduct, mulVec, Finset.mul_sum, hs, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr Finset.sum_comm
  · intro h
    have diag (i : Fin n) : A i i = 0 := by
      have he := h (Pi.single i 1)
      simpa only [form, single_dotProduct, one_mul, mulVec, dotProduct_single, mul_one] using he
    intro i
    refine ⟨diag i, ?_⟩
    intro j
    have he := h (Pi.single i 1 + Pi.single j 1)
    rw [add_comm]
    simpa only [form, mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct,
      one_mul, mulVec, dotProduct_single, mul_one, diag, zero_add, add_zero] using he

private theorem action_left (a : Factor n R) (A : Mat n R) :
    fromLeft (action a) (form A) = form (A * a.invᵀ) := by
  funext x y
  change y ⬝ᵥ A *ᵥ a.invᵀ *ᵥ x = _
  rw [mulVec_mulVec]
  rfl

private theorem action_right (a : Factor n R) (A : Mat n R) :
    fromRight (action a) (form A) = form (a.mat * A) := by
  funext x y
  change (a.matᵀ *ᵥ y) ⬝ᵥ A *ᵥ x = _
  rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec]
  rfl

private theorem represented {ok : Form (Vec n R) R → Bool}
    {B D : Form (Vec n R) R} {l r : List (Layer (Vec n R))}
    (p : Moves ok B l r D) (hb : ∃ A, B = form A)
    (hf : ∀ a ∈ l ++ r, ∃ f : Factor n R, action f = a) : ∃ A, D = form A := by
  induction p with
  | stop => exact hb
  | @left B D a l r h ha p ih =>
    obtain ⟨A, rfl⟩ := hb
    obtain ⟨f, rfl⟩ := hf a (by simp)
    exact ih ⟨_, action_left f A⟩ (fun b hm => hf b (by simp [hm]))
  | @right B D a l r h p ih =>
    obtain ⟨A, rfl⟩ := hb
    obtain ⟨f, rfl⟩ := hf a (by simp)
    refine ih ⟨_, action_right f A⟩ ?_
    intro b hm
    apply hf b
    rw [← List.append_assoc]
    exact List.mem_append_left _ hm

private theorem forward_matrix (fs : List (Factor n R)) (x : Vec n R) :
    forward (fs.map action) x = (fs.map Factor.mat).prodᵀ *ᵥ x := by
  induction fs generalizing x with
  | nil => simp [forward]
  | cons a l ih =>
    rw [List.map_cons, forward, ih, List.map_cons, List.prod_cons, transpose_mul]
    exact mulVec_mulVec x _ _

private theorem matrix_vanishes (fs : List (Factor n R)) (C : Mat n R) :
    vanishes 0 (form C) (fs.map action) ↔
      ∀ x : Vec n R, x ⬝ᵥ ((fs.map Factor.mat).prod * C) *ᵥ x = 0 := by
  simp only [vanishes, form, forward_matrix, mulVec_transpose, ← dotProduct_mulVec,
    mulVec_mulVec]

/-- The finite basis test detects formal vanishing over all commutative rings,
even when pointwise equality of arbitrary polynomials would be insufficient. -/
theorem polynomial_iff [DecidableEq R] (A : Mat n R) :
    (∀ x : Vec n R, x ⬝ᵥ A *ᵥ x = 0) ↔ quadratic A = 0 := by
  constructor
  · intro h
    have ha := (diagonal_test A).mpr h
    rw [alternating, decide_eq_true_eq, entries_form] at ha
    apply (diagonal_test (A.map (MvPolynomial.C : R →+* MvPolynomial (Fin n) R))).mp _
    rw [alternating, decide_eq_true_eq, entries_form]
    intro i
    constructor
    · rw [Matrix.map_apply, (ha i).1, map_zero]
    · intro j
      rw [Matrix.map_apply, Matrix.map_apply, ← map_add, (ha i).2 j, map_zero]
  · intro hp x
    have hx := congrArg (MvPolynomial.eval x) hp
    simpa only [quadratic, form, dotProduct, mulVec, Matrix.map_apply, map_sum, map_mul,
      MvPolynomial.eval_X, MvPolynomial.eval_C, map_zero] using hx

theorem matrix_search : MatrixCorrectness := by
  intro n R _ _ ok C fs
  dsimp only
  have hs := outcome (ok := ok ∘ entries) (test := alternating) fs.length (form C)
    (fs.map action) (List.length_map _)
  cases e : search (ok ∘ entries) alternating fs.length (form C) (fs.map action) with
  | none =>
    rw [e] at hs
    exact ⟨iff_of_true rfl hs, by simp⟩
  | some b =>
    rw [e] at hs
    obtain ⟨l,r,D,he,p,eb⟩ := hs
    have hf : feasible (ok ∘ entries) (form C) (fs.map action) := ⟨l,r,D,he,p⟩
    have hl : ∀ a ∈ l ++ r, ∃ f : Factor n R, action f = a := by
      rw [← he]
      intro a h
      obtain ⟨f,_,hfa⟩ := List.mem_map.mp h
      exact ⟨f,hfa⟩
    obtain ⟨A,rfl⟩ := represented p ⟨C,rfl⟩ hl
    refine ⟨by simp [hf], ?_⟩
    intro b' hb
    have hbb := Option.some.inj hb
    rw [← hbb, eb, diagonal_test, ← (transport 0 p).2, ← he, matrix_vanishes, polynomial_iff]

theorem main : Correctness := ⟨generic_search, matrix_search⟩

#print axioms main

end TwoEnd
