import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Concentration inequalities for beta random variables

Source: https://mathoverflow.net/questions/343857

Upper-tail Chernoff-type concentration bound for a Beta(α, β) distribution with
α, β > 0 and α / (α + β) ≤ t < 1: the tail probability satisfies
  Pr(X ≥ t) ≤ ((α + β) * t / α)^α * ((α + β) * (1 - t) / β)^β.
-/

open MeasureTheory

namespace OMA.S_mo_343857

/-- Upper-tail concentration inequality for the Beta(α, β) distribution on [0, 1]
for any α, β > 0 and α / (α + β) ≤ t < 1. -/
theorem main :
    ∀ (α β t : ℝ), 0 < α → 0 < β → α / (α + β) ≤ t → t < 1 →
      (∫ x in t..1, x ^ (α - 1) * (1 - x) ^ (β - 1)) /
        (∫ x in (0 : ℝ)..1, x ^ (α - 1) * (1 - x) ^ (β - 1)) ≤
        ((α + β) * t / α) ^ α * ((α + β) * (1 - t) / β) ^ β := by
  sorry

end OMA.S_mo_343857
