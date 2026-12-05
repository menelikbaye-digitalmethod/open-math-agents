import Mathlib

namespace OMA.S_mo_144068

open MeasureTheory Filter Topology

/-- MathOverflow 144068, "Maximum of a sequence of $n$ positive random variables where variance
is an increasing function of $n$"
https://mathoverflow.net/questions/144068

For each `n` let `X₁, …, Xₙ` be i.i.d. positive random variables with common law `νₙ`, constant
mean `μ` and variance `σ(n) → ∞`, and let `T(n) = o(σ(n))` be a threshold. Using
`P(X_max > T(n)) = 1 - P(X₁ ≤ T(n))ⁿ`, the asker conjectures that `X_max` exceeds `T(n)` with
high probability, i.e. `1 - νₙ((-∞, T(n)])ⁿ → 1`. We state that claim. -/
theorem main : ∀ (μ : ℝ), 0 < μ → ∀ (σ T : ℕ → ℝ), Tendsto σ atTop atTop →
    T =o[atTop] σ → ∀ ν : ℕ → Measure ℝ, (∀ n, IsProbabilityMeasure (ν n)) →
    (∀ n, ν n (Set.Iic 0) = 0) →
    (∀ n, Integrable (fun x => x) (ν n) ∧ ∫ x, x ∂(ν n) = μ) →
    (∀ n, Integrable (fun x => x ^ 2) (ν n) ∧ ∫ x, (x - μ) ^ 2 ∂(ν n) = σ n) →
    Tendsto (fun n => 1 - (ν n (Set.Iic (T n))).toReal ^ n) atTop (𝓝 1) := by
  sorry

end OMA.S_mo_144068
