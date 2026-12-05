import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.Rat

/-!
# 'Spherically complete' normed fields

Source: https://mathoverflow.net/questions/395813
Credit: @yhay81

Call a metric space spherically complete if every decreasing sequence of closed balls has
nonempty intersection. The question observes: in `ℝ` and `ℂ` with the absolute value, every
decreasing sequence of closed balls has nonempty intersection (by Cantor's intersection
theorem), and this fails for `ℚ`, so the property cannot hold for all Archimedean normed fields.
These three facts are stated here, with the usual metrics `dist x y = |x - y|` (`‖x - y‖` on
`ℂ`). A closed ball is `closedBall c r` with radius `r ≥ 0` (so it is nonempty), and
"decreasing" means `closedBall (c (n+1)) (r (n+1)) ⊆ closedBall (c n) (r n)` for all `n`.

The question's own witness for `ℚ`, the sets `[π - 1/n, π + 1/n] ∩ ℚ`, are not closed balls of
`ℚ` (their center `π` is irrational), so only the failure for `ℚ` itself is stated.

Not stated here: the question itself, about why spherical completeness is usually only
considered for non-Archimedean fields.
-/

namespace OMA.S_mo_395813

open Metric

/-- Every decreasing sequence of closed balls in `ℝ` and in `ℂ` has nonempty intersection, but
some decreasing sequence of closed balls in `ℚ` has empty intersection. -/
theorem main :
    (∀ (c : ℕ → ℝ) (r : ℕ → ℝ), (∀ n, 0 ≤ r n) →
      (∀ n, closedBall (c (n + 1)) (r (n + 1)) ⊆ closedBall (c n) (r n)) →
        (⋂ n, closedBall (c n) (r n)).Nonempty) ∧
    (∀ (c : ℕ → ℂ) (r : ℕ → ℝ), (∀ n, 0 ≤ r n) →
      (∀ n, closedBall (c (n + 1)) (r (n + 1)) ⊆ closedBall (c n) (r n)) →
        (⋂ n, closedBall (c n) (r n)).Nonempty) ∧
    ¬ (∀ (c : ℕ → ℚ) (r : ℕ → ℝ), (∀ n, 0 ≤ r n) →
      (∀ n, closedBall (c (n + 1)) (r (n + 1)) ⊆ closedBall (c n) (r n)) →
        (⋂ n, closedBall (c n) (r n)).Nonempty) := by
  sorry

end OMA.S_mo_395813
