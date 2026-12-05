import Mathlib
/-! # Absolute continuity of the Karhunen-Loeve expansion coefficients
https://mathoverflow.net/questions/481113

A random amplitude in a deterministic direction, with conditionally absolutely
continuous law given the remaining randomness, smooths every mode it overlaps.
-/
namespace OMA.S_mo_481113
open MeasureTheory

theorem main : ∀ {T E Ω : Type*} [MetricSpace T] [CompactSpace T]
    [MeasurableSpace T] [BorelSpace T] [MeasurableSpace E] [MeasurableSpace Ω]
    (μ : Measure T) [IsFiniteMeasure μ] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → T → ℝ) (φ g : T → ℝ) (l : ℝ),
    (∀ ω, Continuous (X ω)) → (∀ t, MemLp (fun ω => X ω t) 2 P) →
    (∀ t, (∫ ω, X ω t ∂P) = 0) → Continuous φ → Continuous g → 0 < l →
    (∫ t, (φ t)^2 ∂μ) = 1 →
    (∀ t, (∫ s, (∫ ω, X ω s * X ω t ∂P) * φ s ∂μ) = l * φ t) →
    ∀ (U : Ω → E) (Z : Ω → ℝ) (R : E → T → ℝ),
    Measurable U → Measurable Z → (∀ u, Continuous (R u)) →
    Measurable (fun u => ∫ t, R u t * φ t ∂μ) →
    P.map (fun ω => (U ω, Z ω)) ≪ (P.map U).prod volume →
    (∀ ω t, X ω t = R (U ω) t + Z ω * g t) →
    (∫ t, g t * φ t ∂μ) ≠ 0 →
    P.map (fun ω => ∫ t, X ω t * φ t ∂μ) ≪ volume := by sorry
end OMA.S_mo_481113
