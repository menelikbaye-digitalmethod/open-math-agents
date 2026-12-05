import Mathlib

/-! Source: https://mathoverflow.net/questions/476945 -/

namespace OMA.S_mo_476945

/-- Characterization for the transport of objectives along a bijection:
it preserves and reflects local minima for every objective exactly
when the bijection is a homeomorphism. -/
theorem main :
    ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] (e : X ≃ Y),
      (∀ (f : X → ℝ) (x : X), IsLocalMin f x ↔ IsLocalMin (f ∘ e.symm) (e x)) ↔
      Continuous e ∧ Continuous e.symm := by sorry

end OMA.S_mo_476945
