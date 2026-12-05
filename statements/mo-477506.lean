import Mathlib

/-!
# Polar changes of variables in the Sobolev ray estimate

Source: https://mathoverflow.net/questions/477506

The two coordinate changes in the question are stated for nonnegative
measurable functions. The angular integral uses the sphere measure induced
by Haar volume. Their consequence is the displayed bound on the ball,
including the factor (2ρ)^n/n.
-/

open MeasureTheory Set Metric
open scoped ENNReal

noncomputable section

namespace OMA.S_mo_477506

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure]

abbrev UnitSphere (E : Type*) [NormedAddCommGroup E] := Metric.sphere (0 : E) 1

abbrev Positive := Set.Ioi (0 : ℝ)

def direction (x y : E) : E := ‖y - x‖⁻¹ • (y - x)

def alongSegment (x y : E) (V : E → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ r in Set.Ioo 0 ‖y - x‖, V (x + r • direction x y)

def alongRay (x : E) (ω : UnitSphere E) (R : ℝ) (V : E → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ r in Set.Ioo 0 R, V (x + r • (ω : E))

def potential (x : E) (B : Set E) (V : E → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ y in B, V y / ENNReal.ofReal (‖y - x‖ ^ (Module.finrank ℝ E - 1))

def angularRays (x : E) (B : Set E) (V : E → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ω : UnitSphere E, ∫⁻ r : Positive, B.indicator V (x + (r : ℝ) • (ω : E))
    ∂(volume.comap Subtype.val) ∂(volume : Measure E).toSphere

def polarSegments (x : E) (B : Set E) (V : E → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ω : UnitSphere E, ∫⁻ R : Positive,
    B.indicator (fun _ : E => alongRay x ω R V) (x + (R : ℝ) • (ω : E))
    ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1) ∂(volume : Measure E).toSphere

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [Nontrivial E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
      (x : E) (V : E → ℝ≥0∞), Measurable V →
      (∀ B : Set E, MeasurableSet B →
        (∫⁻ y in B, alongSegment x y V) = polarSegments x B V) ∧
      (∀ B : Set E, MeasurableSet B → angularRays x B V = potential x B V) ∧
      (∀ (c : E) (ρ : ℝ), 0 < ρ → x ∈ Metric.ball c ρ → ∀ A : Set E, A ⊆ Metric.ball c ρ →
        (∫⁻ y in A, alongSegment x y V) ≤
          ENNReal.ofReal ((2 * ρ) ^ Module.finrank ℝ E / Module.finrank ℝ E) *
            potential x (Metric.ball c ρ) V) := by
  sorry

end OMA.S_mo_477506
