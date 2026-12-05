import Mathlib

/-! Source: https://mathoverflow.net/questions/266235 .
Does the Bochner mean minimize the integral of the squared distance in a Banach space? -/
namespace OMA.S_mo_266235

open MeasureTheory

theorem main : ∀ (X Y : Type) [MeasurableSpace X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → Y), Integrable f μ → MemLp (fun x => ‖f x‖) 2 μ →
    ∀ y : Y, (∫ x, ‖f x - ((μ.real Set.univ)⁻¹ • ∫ t, f t ∂μ)‖ ^ 2 ∂μ) ≤
      ∫ x, ‖f x - y‖ ^ 2 ∂μ := by
  sorry

end OMA.S_mo_266235
