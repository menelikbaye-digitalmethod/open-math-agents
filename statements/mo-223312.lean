import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A radial detection bound for the noncoherent Gaussian phase channel

Source: https://mathoverflow.net/questions/223312

With circular Gaussian noise of unit power, consider a test input of amplitude u²
and a reference output whose input amplitude is bounded by A. A single threshold at
u² - u distinguishes the two output laws with a lower bound on binary relative entropy.
After dividing by the test input's power u⁴, that explicit lower bound tends to one.
This is the threshold estimate used to exclude bounded supports at capacity.
-/

namespace OMA.S_mo_223312

open MeasureTheory Filter
open scoped Topology

/-- Detection probability for the magnitude threshold applied after the additive noise. -/
noncomputable def detector {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (signal noise : Ω → ℂ) (threshold : ℝ) : ℝ :=
  μ.real {w | threshold ≤ ‖signal w + noise w‖}

/-- Binary relative entropy in nats, for an interior reference probability. -/
noncomputable def binaryDivergence (p q : ℝ) : ℝ :=
  -Real.binEntropy p - p * Real.log q - (1 - p) * Real.log (1 - q)

/-- Mutual information of the detector bit when the test symbol is used with probability η. -/
noncomputable def binaryMutualInformation (p q η : ℝ) : ℝ :=
  Real.binEntropy (q + η * (p - q)) - Real.binEntropy q +
    η * (Real.binEntropy q - Real.binEntropy p)

/-- Lower bound on the detector's binary relative entropy. -/
noncomputable def detectionBound (A u : ℝ) : ℝ :=
  (1 - Real.exp (-(u ^ 2))) * (u ^ 2 - u - A) ^ 2 - Real.log 2

/-- The phase-insensitive detector gives divergence per unit test power approaching one. -/
theorem main :
    (∀ A : ℝ, Tendsto (fun u : ℝ => detectionBound A u / u ^ 4) atTop (𝓝 1)) ∧
    (∀ p q : ℝ, 0 < q → q < 1 →
      Tendsto (fun η : ℝ => binaryMutualInformation p q η / η) (𝓝[>] 0)
        (𝓝 (binaryDivergence p q))) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (noise phase reference : Ω → ℂ) (A : ℝ),
      Measurable noise → (∀ w, ‖phase w‖ = 1) → (∀ w, ‖reference w‖ ≤ A) →
      0 ≤ A → (∀ r : ℝ, 0 ≤ r → μ.real {w | r ≤ ‖noise w‖} = Real.exp (-(r ^ 2))) →
      (∀ u : ℝ, 0 < u → A < u ^ 2 - u →
        let p := detector μ (fun w => u ^ 2 • phase w) noise (u ^ 2 - u)
        let q := detector μ reference noise (u ^ 2 - u)
        1 - Real.exp (-(u ^ 2)) ≤ p ∧
        Real.exp (-((u ^ 2 - u + A) ^ 2)) ≤ q ∧
        q ≤ Real.exp (-((u ^ 2 - u - A) ^ 2)) ∧
        0 < q ∧ q < 1 ∧ detectionBound A u ≤ binaryDivergence p q) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ u : ℝ in atTop,
        let p := detector μ (fun w => u ^ 2 • phase w) noise (u ^ 2 - u)
        let q := detector μ reference noise (u ^ 2 - u)
        1 - ε < binaryDivergence p q / u ^ 4) ∧
      (∀ ε : ℝ, 0 < ε → ∃ u : ℝ, 0 < u ∧ ∀ᶠ η : ℝ in 𝓝[>] 0,
        let p := detector μ (fun w => u ^ 2 • phase w) noise (u ^ 2 - u)
        let q := detector μ reference noise (u ^ 2 - u)
        1 - ε < binaryMutualInformation p q η / (η * u ^ 4))) := by
  sorry

end OMA.S_mo_223312
