import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
The concrete experiment for paired starts, in the column-reversed
coordinates of Sections 1 and 10 of the repeated-pairs manuscript.
-/

namespace Anzis.Joint

variable {K : Type*} [Field K]

/-- The starts 0, 1, 4, 5, ... indexed from zero. -/
def pairStart (i : ℕ) : ℕ := 4 * (i / 2) + i % 2

/-- The random digits of the unit series, padded by zero after the finite input. -/
def tape {d : ℕ} (x : Fin d → K) (i : ℕ) : K :=
  if i = 0 then 1 else if h : i - 1 < d then x ⟨i - 1, h⟩ else 0

/-- With the columns reversed, the b free digits in the first row give
test indices b, b + 1, b + 4, ... . -/
def windows (n b : ℕ) {d : ℕ} (x : Fin d → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j =>
    if j.val ≤ pairStart i.val + b then tape x (pairStart i.val + b - j.val) else 0

end Anzis.Joint
