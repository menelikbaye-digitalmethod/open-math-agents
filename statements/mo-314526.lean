import Mathlib

/-!
# Moment conditions for square-root fluctuations

Source: https://mathoverflow.net/questions/314526
Credit: @marcusbuffett
-/

namespace OMA.S_mo_314526

open scoped BigOperators

open MeasureTheory

/-- Uniform upper second and fourth moments and a positive lower second
moment of the normalized centered block sums ensure tightness and uniformly
positive mass away from zero. This also applies to stationary ergodic sequences. -/
theorem main : ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℤ → Ω → ℝ) (v C D : ℝ),
    (∀ i, Measurable (X i)) → 0 < v → 0 ≤ C → 0 ≤ D →
    let mean := ∫ ω, X 1 ω ∂μ
    let Y := fun (n : ℕ) (ω : Ω) =>
      (∑ i ∈ Finset.range (n + 1), (X ((i : ℤ) + 1) ω - mean)) /
        Real.sqrt ((n : ℝ) + 1)
    (∀ n, Integrable (fun ω => Y n ω ^ 2) μ ∧ Integrable (fun ω => Y n ω ^ 4) μ ∧
      v ≤ (∫ ω, Y n ω ^ 2 ∂μ) ∧ (∫ ω, Y n ω ^ 2 ∂μ) ≤ C ∧
      (∫ ω, Y n ω ^ 4 ∂μ) ≤ D) →
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ n, μ.real {ω | R ≤ |Y n ω|} ≤ ε) ∧
    (∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ ∀ n, δ ≤ μ.real {ω | r ≤ |Y n ω|}) := by
  sorry

end OMA.S_mo_314526
