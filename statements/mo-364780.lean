import Mathlib

namespace OMA.S_mo_364780

/-- The source's Dirichlet series starts at one. Mathlib's starts at zero. -/
private noncomputable def hurwitzFromOne (a t : ℝ) : ℂ :=
  let s : ℂ := 1 / 2 + (t : ℂ) * Complex.I
  HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s - 1 / (a : ℂ) ^ s

/-- MathOverflow 364780. On each interval `[η, 1]` away from zero the
implied constant in the critical-line bound is uniform in the shift. -/
theorem main :
    ∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε →
      ∃ C T₀ : ℝ, 0 < C ∧ 1 ≤ T₀ ∧
        ∀ a ∈ Set.Icc η 1, ∀ t : ℝ, T₀ ≤ t →
          ‖hurwitzFromOne a t‖ ≤ C * t ^ ε := by
  sorry

end OMA.S_mo_364780
