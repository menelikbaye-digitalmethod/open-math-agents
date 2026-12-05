import Mathlib

/-!
# A clipped eigenvector with a signed leading eigenspace
The question considers a positive semidefinite matrix and the clipped
fixed-point equation. For X = [[1,-1],[-1,1]], the first clause verifies
positive semidefiniteness. The unit vector (1,0) solves the clipped equation
with λ = 1, while no nonzero nonnegative vector is an ordinary eigenvector
with λ = 2.

Source: https://mathoverflow.net/questions/145028
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_145028

theorem main : (∀ x y : ℝ, 0 ≤ x*(x-y)+y*(y-x)) ∧
    (max (1:ℝ) 0 = 1 ∧ max (-1:ℝ) 0 = 0) ∧
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x-y = 2*x → y-x = 2*y → x=0 ∧ y=0) := by sorry

end OMA.S_mo_145028