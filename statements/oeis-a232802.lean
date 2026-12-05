import Mathlib

/-!
# OEIS A232802: Brocard's problem

Source: https://oeis.org/A232802 (OEIS Foundation, CC BY-SA 4.0).

The entry counts solutions of the Brocard–Ramanujan equation `x! + n = y^2` in bounded
ranges. For `n = 1`, its comments record Brocard's conjecture that there are exactly three
positive integer solution pairs: `(4, 5)`, `(5, 11)`, and `(7, 71)`.

Formalization notes:
* Positive natural-number solutions are used, as in the standard formulation of Brocard's
  problem.
* Equality with the explicit three-element set expresses both that the displayed pairs are
  solutions and that there are no others.
-/

namespace OMA.S_oeis_a232802

/-- The positive solution set in Brocard's problem `x! + 1 = y^2`. -/
def SolutionSet : Set (ℕ × ℕ) :=
  {xy | 0 < xy.1 ∧ 0 < xy.2 ∧ Nat.factorial xy.1 + 1 = xy.2 ^ 2}

/-- Brocard's conjecture: `(4, 5)`, `(5, 11)`, and `(7, 71)` are the only positive
solutions of `x! + 1 = y^2`. -/
theorem main :
    SolutionSet = {(4, 5), (5, 11), (7, 71)} := by
  sorry

end OMA.S_oeis_a232802
