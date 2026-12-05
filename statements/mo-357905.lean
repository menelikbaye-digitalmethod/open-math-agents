import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Data.Set.Card

/-!
# A (discontinuous) initial value problem with exactly two solutions

Source: https://mathoverflow.net/questions/357905

Kneser's theorem says that when `f` is continuous and the initial value problem
`y' = f(x, y)`, `y(x₀) = y₀` has two solutions, it has uncountably many. The question asks
about the general case, where `f` is not required to be continuous:

> Is there an IVP with exactly two solutions?

A solution is a function `y : ℝ → ℝ` that is differentiable at every real `x`, with
`y x₀ = y₀` and `y'(x) = f(x, y(x))` for every `x`. The statement below says that some
right-hand side `f : ℝ → ℝ → ℝ` (with no regularity assumed) and some initial condition
`(x₀, y₀)` have exactly two such solutions. `Set.ncard` is `0` on infinite sets, so
`ncard = 2` means the solution set is finite with exactly two elements.
-/

namespace OMA.S_mo_357905

theorem main :
    ∃ (f : ℝ → ℝ → ℝ) (x₀ y₀ : ℝ),
      {y : ℝ → ℝ | y x₀ = y₀ ∧ ∀ x : ℝ, HasDerivAt y (f x (y x)) x}.ncard = 2 := by
  sorry

end OMA.S_mo_357905
