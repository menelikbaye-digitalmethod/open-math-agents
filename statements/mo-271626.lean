import Mathlib

/-!
# Linear programming with an infinite matrix

Source: https://mathoverflow.net/questions/271626 (user3433489, CC BY-SA)
Matrix: https://i.sstatic.net/y9V9a.jpg
Credit: @ANaka
-/

namespace OMA.S_mo_271626

/-- Feasibility for the displayed matrix, with coordinates numbered from one.
The pair-sum equations cover rows 1, 3, 4, 6, 7, 9, 10, and so on.
The two exceptional equations are rows 2 and 5. For the tail we continue
the two displayed progressions of column indices in rows 8, 14, … and
11, 17, …, respectively. -/
def Feasible (x : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 0 ≤ x (n + 1)) ∧
  (∀ k : ℕ, x (2 * k + 1) + x (2 * k + 2) = 1) ∧
  x 1 - x 3 = 0 ∧
  x 1 - x 3 - x 7 = -1 ∧
  (∀ k : ℕ, x (4 * k + 3) - x (4 * k + 5) + x (4 * k + 7) - x (8 * k + 11) = 0) ∧
  (∀ k : ℕ, x (2 * k + 1) + x (4 * k + 5) - x (4 * k + 7) - x (8 * k + 15) = 0)

/-- The proposed lower bound on the objective, attained by the solution whose
odd coordinates are one and whose even coordinates are zero. -/
theorem main : ∀ x : ℕ → ℝ, Feasible x → 1 ≤ x 3 := by
  sorry

end OMA.S_mo_271626
