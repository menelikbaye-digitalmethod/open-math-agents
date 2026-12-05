import Mathlib

/-!
# Integral basis of an extension of complete fields

Source: https://mathoverflow.net/questions/245086
Credit: @marcusbuffett
-/

namespace OMA.S_mo_245086

open scoped BigOperators

/-- A discrete valuation ring's integral closure in a finite extension
of its fraction field has an integral basis of the field extension degree
whenever the integral closure is module-finite, as in the complete DVR
case. The extension is allowed to be inseparable. -/
theorem main :
    ∀ (A K L : Type) [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
      [Field K] [Field L] [Algebra A K] [IsFractionRing A K]
      [Algebra A L] [Algebra K L] [IsScalarTower A K L] [FiniteDimensional K L]
      [Module.Finite A (integralClosure A L)],
      Nonempty (Module.Basis (Fin (Module.finrank K L)) A (integralClosure A L)) := by
  sorry

end OMA.S_mo_245086
