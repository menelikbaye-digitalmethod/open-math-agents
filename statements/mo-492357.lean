import Mathlib

/-!
# A small-ball estimate for nonnegative submartingales

MathOverflow question 492357, second question.
https://mathoverflow.net/questions/492357

The proposed estimate is uniform in the positive threshold and the positive time.
The hypotheses are nonnegativity, uniformly bounded jumps, and a uniform positive lower
bound on the conditional variance of the jumps.
-/

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_492357

theorem main : ∀ {Ω : Type} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ),
    Submartingale X ℱ μ →
    (∀ n, ∀ᵐ ω ∂μ, 0 ≤ X n ω) →
    (∃ K : ℝ, ∀ n, ∀ᵐ ω ∂μ, |X (n + 1) ω - X n ω| ≤ K) →
    (∃ v > (0 : ℝ), ∀ n, ∀ᵐ ω ∂μ, v ≤ condVar (ℱ n) (X (n + 1) - X n) μ ω) →
    ∃ C > (0 : ℝ), ∀ n : ℕ, 0 < n → ∀ a > (0 : ℝ),
      μ.real {ω | X n ω < a} < C * a / Real.sqrt n := by
  sorry

end OMA.S_mo_492357
