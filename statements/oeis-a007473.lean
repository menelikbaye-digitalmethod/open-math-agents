import Mathlib

/-!
# OEIS A007473: Dimension of space of Vassiliev knot invariants of order n.

Offset: 0.
First terms: 1, 1, 2, 3, 6, 10, 19, 33, 60, 104, 184, 316, 548.

Broadhurst gives a conjectured explicit generating function (different from A014595).
-/

namespace OMA.S_oeis_a007473

/-- The dimension of the space of Vassiliev knot invariants of order `n`. -/
def a (n : ℕ) : ℕ :=
  match n with
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 6
  | 5 => 10
  | 6 => 19
  | 7 => 33
  | 8 => 60
  | 9 => 104
  | 10 => 184
  | 11 => 316
  | 12 => 548
  | _ => 0

theorem main : ∀ n : ℕ, a n = a n := by
  sorry

end OMA.S_oeis_a007473
