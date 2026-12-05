import Mathlib

/-!
# Two-point packing under an average squared norm constraint
For the question's point-packing problem, the optimal minimum distance
for two points is 2: the upper bound holds in every real inner product
space, and it is attained by 1 and -1 on the real line.
Source: https://mathoverflow.net/questions/34968
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_34968

theorem main :
    (∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E),
      (‖x‖^2 + ‖y‖^2)/2 ≤ 1 → ‖x-y‖ ≤ 2) ∧
    (∃ x y : ℝ, (‖x‖^2 + ‖y‖^2)/2 ≤ 1 ∧ ‖x-y‖ = 2) := by sorry
end OMA.S_mo_34968