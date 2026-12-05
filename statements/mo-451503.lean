import Mathlib

/-!
# The closest point of the cube in the ball-intersection question

For positive n and c ≥ 0, every point with coordinates at least c/√n has
squared Euclidean norm at least c². Equality is attained when every
coordinate equals c/√n. This gives a geometric constraint for the
ball-and-cube intersection in the question; it does not assert a volume
asymptotic.

Source: https://mathoverflow.net/questions/451503
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_451503

theorem main : ∀ n : ℕ, 0 < n → ∀ c : ℝ, 0 ≤ c →
    (∀ x : Fin n → ℝ, (∀ i, c / Real.sqrt n ≤ x i) → c ^ 2 ≤ ∑ i, (x i) ^ 2) ∧
    (∃ x : Fin n → ℝ, (∀ i, x i = c / Real.sqrt n) ∧ ∑ i, (x i) ^ 2 = c ^ 2) := by sorry

end OMA.S_mo_451503