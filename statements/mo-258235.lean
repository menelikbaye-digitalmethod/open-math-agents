import Mathlib

/-!
# Definite integral involving inverse regularized incomplete beta functions

Source: https://mathoverflow.net/questions/258235
Credit: @marcusbuffett
-/

namespace OMA.S_mo_258235

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

/-- The generalized inverse of the beta CDF on its support. -/
noncomputable def quantile (a b t : ℝ) : ℝ :=
  sInf {x : ℝ | x ∈ Icc 0 1 ∧ t ≤ cdf (betaMeasure a b) x}

/-- The product integral of two beta quantiles lies between their left and right grid sums. The width of the resulting enclosure is at most the reciprocal of the number of grid intervals. -/
theorem main : ∀ (a₁ b₁ a₂ b₂ : ℝ) (n : ℕ), 0 < a₁ → 0 < b₁ → 0 < a₂ → 0 < b₂ → 0 < n →
    let f := fun t => quantile a₁ b₁ t * quantile a₂ b₂ t
    let L := (∑ i ∈ Finset.range n, f ((i : ℝ) / n)) / n
    let R := (∑ i ∈ Finset.range n, f (((i : ℝ) + 1) / n)) / n
    L ≤ (∫ t in (0 : ℝ)..1, f t) ∧ (∫ t in (0 : ℝ)..1, f t) ≤ R ∧ R - L ≤ 1 / n := by sorry

end OMA.S_mo_258235
