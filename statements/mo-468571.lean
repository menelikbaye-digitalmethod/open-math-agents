import Mathlib

/-! # Feynman–Kac formula for other operators

Source: https://mathoverflow.net/questions/468571

A finite-state jump generator `r • (K - 1)` has a probabilistic semigroup formula:
its transition matrix is the mixture of the n-step transition matrices with the
law of an independent Poisson clock. Acting on a payoff gives its expectation.
-/
namespace OMA.S_mo_468571

theorem main : ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S]
    (K : Matrix S S ℝ), (∀ i j, 0 ≤ K i j) → (∀ i, ∑ j, K i j = 1) →
    ∀ r t : ℝ, 0 < r → 0 < t →
    NormedSpace.exp (t • (r • (K - 1))) =
      ∑' n : ℕ, (Real.exp (-(r*t)) * (r*t)^n / n.factorial) • K^n := by sorry

end OMA.S_mo_468571
