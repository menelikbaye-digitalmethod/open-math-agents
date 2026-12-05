import Mathlib

open scoped BigOperators

namespace OMA.S_mo_394893

/-- With a uniformly distributed binary outcome and a constant observation, the unique
unconditional risk minimizer can fail to minimize the conditional risk at either outcome.
The expectation of the conditional minimum can also be strictly below the minimum risk. -/
theorem main :
    ∃ (loss : Fin 3 → Fin 2 → ℝ) (best : Fin 3) (conditionalBest : Fin 2 → Fin 3),
      (∀ θ x, 0 ≤ loss θ x) ∧
      (∀ θ, θ ≠ best → (∑ x, loss best x) / 2 < (∑ x, loss θ x) / 2) ∧
      (∀ x θ, θ ≠ conditionalBest x → loss (conditionalBest x) x < loss θ x) ∧
      (∀ x, conditionalBest x ≠ best) ∧
      (∑ x, loss (conditionalBest x) x) / 2 < (∑ x, loss best x) / 2 := by
  sorry

end OMA.S_mo_394893
