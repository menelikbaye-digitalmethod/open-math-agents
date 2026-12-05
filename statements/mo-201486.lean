import Mathlib

/-!
# A two-coordinate max-min problem
The question asks about max over the Euclidean unit sphere of the minimum
absolute value of given linear functionals. For the two coordinate
functionals on ℝ², the squared minimum has maximum 1/2.

Source: https://mathoverflow.net/questions/201486
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_201486

theorem main : (∀ x y : ℝ, x^2+y^2=1 → min (x^2) (y^2) ≤ 1/2) ∧
    ∃ x y : ℝ, x^2+y^2=1 ∧ min (x^2) (y^2) = 1/2 := by sorry

end OMA.S_mo_201486