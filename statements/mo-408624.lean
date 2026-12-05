import Mathlib

/-!
# The base measure on the space of sufficient statistics

Source: https://mathoverflow.net/questions/408624

The measure on the statistic space is the pushforward of the observation
measure after weighting by the exponential carrier. The distribution of
the statistic has the stated exponential density relative to that measure,
even when the statistic is many-to-one.
-/

namespace OMA.S_mo_408624

open MeasureTheory
open scoped ENNReal

universe u

noncomputable def tilt {n : ℕ} (theta : Fin n → ℝ) (psi : ℝ) (z : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp ((∑ i, theta i * z i) - psi))

theorem main : ∀ (Ω : Type u) [MeasurableSpace Ω] (dx : Measure Ω) (n : ℕ)
    (stat : Ω → Fin n → ℝ) (carrier : Ω → ℝ) (theta : Fin n → ℝ) (psi : ℝ),
    Measurable stat → Measurable carrier →
    let μ := Measure.map stat (dx.withDensity fun x => ENNReal.ofReal (Real.exp (carrier x)))
    (∀ S : Set (Fin n → ℝ), MeasurableSet S →
      μ S = ∫⁻ x in stat ⁻¹' S, ENNReal.ofReal (Real.exp (carrier x)) ∂dx) ∧
    Measure.map stat (dx.withDensity fun x =>
      ENNReal.ofReal (Real.exp ((∑ i, theta i * stat x i) + carrier x - psi))) =
      μ.withDensity (tilt theta psi) := by
  sorry

end OMA.S_mo_408624
