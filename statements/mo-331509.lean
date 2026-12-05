import Mathlib

/-! Source: https://mathoverflow.net/questions/331509 -/

namespace OMA.S_mo_331509

open MeasureTheory

/-- A point of the finite-dimensional approximating subspace is a best
L¹ approximation exactly when its residual has a norming functional of
norm at most one which annihilates the approximating subspace. -/
theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ],
      ∀ (Y : Submodule ℝ (Lp ℝ 1 μ)) [FiniteDimensional ℝ Y],
      ∀ (f g : Lp ℝ 1 μ), g ∈ Y →
        ((∀ h ∈ Y, ‖f - g‖ ≤ ‖f - h‖) ↔
          ∃ ℓ : Lp ℝ 1 μ →L[ℝ] ℝ,
            ‖ℓ‖ ≤ 1 ∧ (∀ h ∈ Y, ℓ h = 0) ∧ ℓ (f - g) = ‖f - g‖) := by sorry

end OMA.S_mo_331509
