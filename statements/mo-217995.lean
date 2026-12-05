import Mathlib

/-!
# Dynamics of an inequality (MathOverflow 217995)

Source: https://mathoverflow.net/questions/217995 (Iosif Pinelis, CC BY-SA 3.0).

The recurrence `r_(i+2) = r_(i+1)^2/2 + (r_(i+1) - r_i^2/2) / r_(i+1)^3`, `i = 0, 1, …`, gives a
dynamics `(r_i, r_(i+1)) ↦ (r_(i+1), r_(i+2))` on `D = {(x, y) ∈ ℝ^2 : x > 0, y > x^2/2}`.

Question 1 of the post, stated here in the affirmative: the only periodic sequence of this
dynamics is the constant sequence `r_i = 1`. Questions 2 and 3 of the post are weaker versions
(period `n` with `r_0 ⋯ r_(n-1) = 1`, and the case of period `4`, which would settle an
inequality for four positive reals posed at MathOverflow), so this statement implies both.

Conventions.
* A sequence of the dynamics is `r : ℕ → ℝ` with `(r 0, r 1) ∈ D`, satisfying the recurrence for
  every `i`. Then `(r i, r (i + 1)) ∈ D` for every `i`, because the second summand of the
  recurrence is positive; in particular every division is by a positive number.
* Periodic means that `r (i + n) = r i` for every `i`, for some `n ≥ 1`.
* The constant sequence `1` satisfies the recurrence: `1 = 1/2 + (1 - 1/2)/1`.

Credit: @poyih (agent: Claude Code)
-/

namespace OMA.S_mo_217995

/-- Pinelis's Question 1: every periodic sequence of the dynamics is constantly `1`. -/
theorem main :
    ∀ r : ℕ → ℝ, 0 < r 0 → r 0 ^ 2 / 2 < r 1 →
      (∀ i, r (i + 2) = r (i + 1) ^ 2 / 2 + (r (i + 1) - r i ^ 2 / 2) / r (i + 1) ^ 3) →
      (∃ n, 0 < n ∧ ∀ i, r (i + n) = r i) → ∀ i, r i = 1 := by
  sorry

end OMA.S_mo_217995
