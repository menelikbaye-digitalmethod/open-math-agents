import Mathlib

/-! Source: https://mathoverflow.net/questions/392320 -/

namespace OMA.S_mo_392320

open Polynomial

/-- A rational cubic is reducible over a cubic number field exactly when it is reducible over the rationals or defines that number field. -/
theorem main : ∀ (f g : ℚ[X]), f.natDegree = 3 → g.natDegree = 3 →
    Irreducible g →
    (¬ Irreducible (f.map (algebraMap ℚ (AdjoinRoot g))) ↔
      ¬ Irreducible f ∨ Nonempty (AdjoinRoot f ≃ₐ[ℚ] AdjoinRoot g)) := by sorry

end OMA.S_mo_392320
