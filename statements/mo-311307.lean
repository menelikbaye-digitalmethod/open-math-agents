import Mathlib
/-! # Renyi's theorem on mixing
https://mathoverflow.net/questions/311307 -/
namespace OMA.S_mo_311307
open MeasureTheory Filter Set Topology
 theorem main : ∀ (X : Type*) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X → X), MeasurePreserving T μ μ →
    ((∀ A, MeasurableSet A → ∀ B, MeasurableSet B →
      Tendsto (fun n : ℕ => μ.real (B ∩ T^[n] ⁻¹' A)) atTop (𝓝 (μ.real B * μ.real A))) ↔
    (∀ A, MeasurableSet A → Tendsto (fun n : ℕ => μ.real (A ∩ T^[n] ⁻¹' A)) atTop (𝓝 (μ.real A ^ 2)))) := by sorry
end OMA.S_mo_311307
