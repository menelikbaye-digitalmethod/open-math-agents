import Mathlib

/-! Source: https://mathoverflow.net/questions/429443 -/

namespace OMA.S_mo_429443

/-- Pulling back the ordinary metric uniformity along exp gives another
compatible uniformity on the additive real group. The four usual group
uniformities coincide with the ordinary uniformity on this group. -/
theorem main :
    let ordinary : UniformSpace ℝ := inferInstance
    let exponential := UniformSpace.comap Real.exp ordinary
    exponential.toTopologicalSpace = ordinary.toTopologicalSpace ∧
      exponential ≠ ordinary := by sorry

end OMA.S_mo_429443
