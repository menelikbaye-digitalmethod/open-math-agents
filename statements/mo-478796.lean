import Mathlib

open MeasureTheory

namespace OMA.S_mo_478796

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) [SigmaFinite μ]
      (K : Ω → Ω → ℝ) (f : Ω → ℝ),
      MeasureTheory.MemLp (fun p : Ω × Ω => K p.1 p.2) 2 (μ.prod μ) →
      MeasureTheory.MemLp f 2 μ →
      (∀ h, MeasureTheory.MemLp h 2 μ →
        ∀ y, MeasureTheory.Integrable (fun x => K x y * f x * h x) μ) →
      ((∀ h, MeasureTheory.MemLp h 2 μ →
        ∀ y, ∫ x, K x y * f x * h x ∂μ = 0)
      ↔
      (∀ y, ∀ᵐ x ∂μ, K x y * f x = 0)) := by
  sorry

end OMA.S_mo_478796
