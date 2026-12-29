import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
Two-ended testing of a diagonal identity. Lean 4.19.0, Mathlib v4.19.0.

For the application, V is a finite free module over the truncated polynomial
ring R. A layer acts by its transpose. Only a layer used on the left requires
a two-sided inverse. The formulation also covers arbitrary sets and maps.
-/
namespace TwoEnd

variable {V R : Type}

structure Layer (V : Type) where
  apply : V → V
  undo : V → V
  canLeft : Bool
  undoApply : canLeft = true → ∀ x, undo (apply x) = x
  applyUndo : canLeft = true → ∀ x, apply (undo x) = x

abbrev Form (V R : Type) := V → V → R

def forward : List (Layer V) → V → V
  | [], x => x
  | a :: l, x => forward l (a.apply x)

def backward : List (Layer V) → V → V
  | [], x => x
  | a :: l, x => a.undo (backward l x)

def vanishes (z : R) (B : Form V R) (fs : List (Layer V)) : Prop :=
  ∀ x, B x (forward fs x) = z

def fromLeft (a : Layer V) (B : Form V R) : Form V R :=
  fun x y => B (a.undo x) y

def fromRight (a : Layer V) (B : Form V R) : Form V R :=
  fun x y => B x (a.apply y)

/-- A cap-respecting sequence of moves consumes the prefix l and suffix r.
Both lists are stored in their original input order. It may stop at any node.
The unconsumed middle, if any, need not enter into the cost test. -/
inductive Moves (ok : Form V R → Bool) :
    Form V R → List (Layer V) → List (Layer V) → Form V R → Prop where
  | stop {B} : ok B = true → Moves ok B [] [] B
  | left {B D a l r} : ok B = true → a.canLeft = true →
      Moves ok (fromLeft a B) l r D → Moves ok B (a :: l) r D
  | right {B D a l r} : ok B = true →
      Moves ok (fromRight a B) l r D → Moves ok B l (r ++ [a]) D

def feasible (ok : Form V R → Bool) (B : Form V R) (fs : List (Layer V)) : Prop :=
  ∃ l r D, fs = l ++ r ∧ Moves ok B l r D

/-- A reference search. The first path to reach a leaf decides the answer.
A failed path returns none. Memoization is justified by state uniqueness. -/
def search (ok test : Form V R → Bool) :
    Nat → Form V R → List (Layer V) → Option Bool
  | _, B, [] => if ok B then some (test B) else none
  | 0, _, _ :: _ => none
  | n+1, B, a :: l =>
    if ok B then
      let leftResult :=
        if a.canLeft then search ok test n (fromLeft a B) l else none
      match leftResult with
      | some b => some b
      | none => search ok test n (fromRight ((a :: l).getLast (by simp)) B)
                  (a :: l).dropLast
    else none

def SearchCorrectness : Prop :=
  ∀ (V R : Type) (z : R) (ok test : Form V R → Bool),
    (∀ B, ok B = true → (test B = true ↔ ∀ x, B x x = z)) →
    (∀ (B D : Form V R) (l r : List (Layer V)), Moves ok B l r D →
      (D = fun x y => B (backward l x) (forward r y)) ∧
      (vanishes z B (l ++ r) ↔ ∀ x, D x x = z)) ∧
    (∀ B fs, (search ok test fs.length B fs = none ↔ ¬ feasible ok B fs) ∧
      ∀ b, search ok test fs.length B fs = some b →
        (b = true ↔ vanishes z B fs))


open Matrix
abbrev Mat (n : Nat) (R : Type) := Matrix (Fin n) (Fin n) R
abbrev Vec (n : Nat) (R : Type) := Fin n → R

variable {n : Nat} [CommRing R]

/-- A factor can be used at either end when enabled. Otherwise only its
matrix is used and the inverse field may be arbitrary. -/
structure Factor (n : Nat) (R : Type) [CommRing R] where
  mat : Mat n R
  inv : Mat n R
  canLeft : Bool
  cancel : canLeft = true → mat * inv = 1
  cancel' : canLeft = true → inv * mat = 1

def action (a : Factor n R) : Layer (Vec n R) where
  apply := a.matᵀ.mulVec
  undo := a.invᵀ.mulVec
  canLeft := a.canLeft
  undoApply := by
    intro ha x
    rw [mulVec_mulVec, ← transpose_mul, a.cancel ha, transpose_one, one_mulVec]
  applyUndo := by
    intro ha x
    rw [mulVec_mulVec, ← transpose_mul, a.cancel' ha, transpose_one, one_mulVec]

def form (A : Mat n R) : Form (Vec n R) R := fun x y => y ⬝ᵥ A *ᵥ x

def entries (B : Form (Vec n R) R) : Mat n R :=
  fun i j => B (Pi.single j 1) (Pi.single i 1)

def alternating [DecidableEq R] (B : Form (Vec n R) R) : Bool :=
  decide (∀ i, entries B i i = 0 ∧ ∀ j, entries B i j + entries B j i = 0)

/-- The endpoint vector consists of fresh, formal commuting variables. -/
noncomputable def quadratic (A : Mat n R) : MvPolynomial (Fin n) R :=
  form (A.map MvPolynomial.C) MvPolynomial.X MvPolynomial.X

def MatrixCorrectness : Prop :=
  ∀ (n : Nat) (R : Type) [CommRing R] [DecidableEq R]
    (ok : Mat n R → Bool) (C : Mat n R) (fs : List (Factor n R)),
    let acts := fs.map action
    let out := search (ok ∘ entries) alternating fs.length (form C) acts
    (out = none ↔ ¬ feasible (ok ∘ entries) (form C) acts) ∧
    ∀ b, out = some b →
      (b = true ↔ quadratic ((fs.map Factor.mat).prod * C) = 0)

def Correctness : Prop := SearchCorrectness ∧ MatrixCorrectness

end TwoEnd
