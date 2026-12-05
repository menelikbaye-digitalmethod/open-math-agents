import Mathlib

namespace OMA.S_arxiv_2009_05000

open Filter Topology

/-- The largest number of primes in an interval `(a, a + y]` with
left endpoint `x < a ≤ 2 * x`, as in the displayed definition of `M(x,y)`. -/
noncomputable def maxPrimeCount (x y : ℝ) : ℕ :=
  sSup {k | ∃ a : ℝ, x < a ∧ a ≤ 2 * x ∧
    k = {p : ℕ | p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ a + y}.ncard}

/-- Granville and Lumley's conjectural asymptotic (1) for the maximum
prime count when `log x ≤ y` and `y = o((log x)^2)`.
Source: https://arxiv.org/html/2009.05000 -/
theorem main :
    ∀ y : ℝ → ℝ,
      (∀ᶠ x in atTop, Real.log x ≤ y x) →
      Tendsto (fun x => y x / (Real.log x)^2) atTop (𝓝 0) →
      Tendsto (fun x =>
        (maxPrimeCount x (y x) : ℝ) * Real.log ((Real.log x)^2 / y x) /
          Real.log x) atTop (𝓝 1) := by
  sorry

end OMA.S_arxiv_2009_05000
