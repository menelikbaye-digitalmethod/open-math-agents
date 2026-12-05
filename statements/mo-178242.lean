import Mathlib

namespace OMA.S_mo_178242

open MeasureTheory

/-- MathOverflow 178242, "Sets Closed under Stochastic Dominance Ordering"
https://mathoverflow.net/questions/178242

For distributions with cdfs `F` and `G`, `F` first-order stochastically dominates `G` when
`F(x) ≤ G(x)` for all `x`. A set of distributions has a minimum if it contains an element `m`
that is dominated by every element. The asker asks: is there such a minimum for the set
`T(μ, σ)` of all positive random variables with mean `μ` and variance `σ²`? We state the
positive answer (for every `μ > 0`, `σ > 0`), with laws as probability measures on `ℝ`
giving no mass to `(-∞, 0]` and cdf `x ↦ P (Iic x)`. -/
theorem main : ∀ μ σ : ℝ, 0 < μ → 0 < σ →
    let T : Set (Measure ℝ) := {P | IsProbabilityMeasure P ∧ P (Set.Iic 0) = 0 ∧
      Integrable (fun x => x) P ∧ Integrable (fun x => x ^ 2) P ∧
      ∫ x, x ∂P = μ ∧ ∫ x, (x - μ) ^ 2 ∂P = σ ^ 2}
    ∃ m ∈ T, ∀ P ∈ T, ∀ x : ℝ, P (Set.Iic x) ≤ m (Set.Iic x) := by
  sorry

end OMA.S_mo_178242
