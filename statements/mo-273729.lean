import Mathlib

namespace OMA.S_mo_273729

open MeasureTheory

/-- MathOverflow 273729, "A question on probability measure on the unit ball of Banach spaces"
https://mathoverflow.net/questions/273729

Let `X` be a Banach space and `(x*ₙ)` a sequence in `X*` with `∑ₙ |⟨x*ₙ, x⟩| ≤ ‖x‖` for all `x`.
Is there a probability measure `μ` on the closed unit ball `B_{X*}` of `X*` with
`∑ₙ |⟨x*ₙ, x⟩| ≤ ∫_{B_{X*}} |⟨x*, x⟩| dμ(x*)` for each `x ∈ X`? We state the asked existence claim
(real scalars, `X*` with its Borel σ-algebra; `μ` is carried by the closed unit ball). -/
theorem main : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [MeasurableSpace (X →L[ℝ] ℝ)] [BorelSpace (X →L[ℝ] ℝ)] (xs : ℕ → X →L[ℝ] ℝ),
    (∀ x : X, Summable (fun n => |xs n x|) ∧ ∑' n, |xs n x| ≤ ‖x‖) →
    ∃ μ : Measure (X →L[ℝ] ℝ), IsProbabilityMeasure μ ∧ μ (Metric.closedBall 0 1)ᶜ = 0 ∧
      ∀ x : X, ∑' n, |xs n x| ≤ ∫ φ, |φ x| ∂μ := by
  sorry

end OMA.S_mo_273729
