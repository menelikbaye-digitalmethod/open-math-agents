import Mathlib

/-!
# External covering numbers and lower ball Hausdorff measure

Source: https://mathoverflow.net/questions/397000
Credit: @marcusbuffett

For a nonempty compact metric space, the proposed upper bound of the
external covering number by a constant times the infimum of ball
Hausdorff measures holds exactly when every ball of positive radius
has infinite measure in the stated positive dimension. In that case
the constant can be chosen to be one for all the spaces in question.
The proposed power bound with positive exponent is also impossible
as the positive radius tends to zero.
-/

namespace OMA.S_mo_397000

open MeasureTheory Metric

noncomputable def openCoveringNumber (X : Type) [MetricSpace X] (ε : ℝ) : ENNReal :=
  ⨅ (n : ℕ) (_ : 0 < n) (_ : ∃ x : Fin n → X, ∀ y : X, ∃ i, y ∈ ball (x i) ε),
    (n : ENNReal)

theorem main :
    ∀ (X : Type) [MetricSpace X] [CompactSpace X] [Nonempty X]
      [MeasurableSpace X] [BorelSpace X] (r : ℝ), 0 < r →
      ((∃ C : NNReal, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
        openCoveringNumber X ε ≤ (C : ENNReal) * ⨅ x : X, μH[r] (ball x ε)) ↔
          ∀ (x : X) (ε : ℝ), 0 < ε → (μH[r] (ball x ε) : ENNReal) = ⊤) ∧
      ¬ ∃ (κ : ℝ) (ε₀ : ℝ), 0 < κ ∧ 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo 0 ε₀,
        openCoveringNumber X ε ≤ ENNReal.ofReal (κ * ε ^ r) := by
  sorry

end OMA.S_mo_397000
