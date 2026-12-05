import Mathlib

/-!
# Strict stationarity of a moving average and its innovations

Source: https://mathoverflow.net/questions/428247

Strict stationarity is invariance of all finite-dimensional laws under integer
time shifts. The summability hypothesis makes the moving average a well-defined
series almost surely at each time. The original square-summability assumption
on the coefficients permits the zero coefficient sequence.
-/

open MeasureTheory

namespace OMA.S_mo_428247

def stationary {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℤ → Ω → ℝ) : Prop :=
  ∀ (n : ℕ) (times : Fin n → ℤ) (shift : ℤ),
    Measure.map (fun ω i => X (times i + shift) ω) μ =
      Measure.map (fun ω i => X (times i) ω) μ

noncomputable def movingAverage {Ω : Type} (a : ℕ → ℝ) (e : ℤ → Ω → ℝ) :
    ℤ → Ω → ℝ :=
  fun t ω => ∑' j : ℕ, a j * e (t - (j : ℤ)) ω

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω], ∀ (μ : Measure Ω), IsProbabilityMeasure μ →
      ∀ (a : ℕ → ℝ) (e : ℤ → Ω → ℝ), Summable (fun j => a j ^ 2) →
      (∀ t, Measurable (e t)) →
      (∀ t, Integrable (fun ω => e t ω ^ 2) μ) →
      (∀ t, (∫ ω, e t ω ∂μ) = 0) →
      (∀ s t, s ≠ t → (∫ ω, e s ω * e t ω ∂μ) = 0) →
      (∀ t, ∀ᵐ ω ∂μ, Summable (fun j : ℕ => a j * e (t - (j : ℤ)) ω)) →
      (stationary μ (movingAverage a e) ↔ stationary μ e) := by
  sorry

end OMA.S_mo_428247
