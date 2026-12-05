import Mathlib

/-!
# Concentration inequality for score functions of exponential families

Source: https://mathoverflow.net/questions/260082
Problem by Steve (MathOverflow; CC BY-SA 4.0).

Let `p(x) = c(x) * exp (x * θ - b θ)` be the density of a continuous one-parameter
exponential family distribution on `ℝ` with parameter `θ ∈ ℝ`, and let
`S(x) = deriv (fun y => Real.log (p y)) x = θ + deriv c x / c x` be its score function,
satisfying `𝔼[S(X)] = 0` and finite Fisher information `Var[S(X)] = I_p < ∞`.
For `n` i.i.d. draws `X₁, ..., Xₙ ~ p`, does there exist a universal stretched-exponential
concentration bound `P((1 / n) * ∑ i, S(Xᵢ) > t) ≤ exp (-n * C * t ^ α)` for some `C > 0`
and `α > 0`?
-/

namespace OMA.S_mo_260082

open MeasureTheory

/-- Probability measure on `ℝ` with density `p` with respect to Lebesgue measure. -/
noncomputable def densityMeasure (p : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (p x))

/-- Can a stretched-exponential upper tail bound
`P((1 / n) * ∑ i, S(Xᵢ) > t) ≤ exp (-n * C * t ^ α)` hold for every smooth continuous
one-parameter exponential family `p(x) = c(x) * exp (x * θ - b θ)` on `ℝ` with zero score
mean and finite Fisher information? -/
theorem main :
    ∀ (c : ℝ → ℝ) (θ : ℝ) (b : ℝ → ℝ),
      ContDiff ℝ ⊤ c →
      (∀ x : ℝ, 0 < c x) →
      (∀ η : ℝ, Integrable (fun x : ℝ => c x * Real.exp (x * η))) →
      (∀ η : ℝ, ∫ x : ℝ, c x * Real.exp (x * η - b η) = 1) →
      let p : ℝ → ℝ := fun x => c x * Real.exp (x * θ - b θ)
      let S : ℝ → ℝ := fun x => deriv (fun y => Real.log (p y)) x
      Integrable (fun x : ℝ => S x * p x) →
      (∫ x : ℝ, S x * p x = 0) →
      Integrable (fun x : ℝ => S x ^ 2 * p x) →
      ∃ C : ℝ, 0 < C ∧ ∃ α : ℝ, 0 < α ∧
        ∀ (n : ℕ), 1 ≤ n → ∀ t : ℝ, 0 < t →
          (Measure.pi (fun _ : Fin n => densityMeasure p)).real
            {ω : Fin n → ℝ | t < (n : ℝ)⁻¹ * ∑ i : Fin n, S (ω i)} ≤
              Real.exp (-(n : ℝ) * C * t ^ α) := by
  sorry

end OMA.S_mo_260082
