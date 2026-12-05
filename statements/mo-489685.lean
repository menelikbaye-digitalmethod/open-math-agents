import Mathlib

/-! Source: https://mathoverflow.net/questions/489685 -/

namespace OMA.S_mo_489685

open MeasureTheory Set

abbrev domain : Set ℝ := Ioo 0 1

-- Any continuous function representing the identity kernel would give the
-- identity almost everywhere on every square-integrable input.

/-- A bounded operator on the stated L² space need not have a continuous kernel, as shown by the identity operator. -/
theorem main : ¬ ∃ K : ℝ × ℝ → ℝ, ContinuousOn K (domain ×ˢ domain) ∧
    ∀ f : ℝ → ℝ, MemLp f 2 (volume.restrict domain) →
      (fun x => ∫ y in domain, K (x, y) * f y) =ᵐ[volume.restrict domain] f := by sorry

end OMA.S_mo_489685
