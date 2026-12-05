import Mathlib

/-! Source: https://mathoverflow.net/questions/199057 -/

namespace OMA.S_mo_199057

/-- A sufficient condition to descend Noetherianity from the maximal-ideal
completion of a local ring with finitely generated maximal ideal. -/
theorem main : ∀ (A : Type) [CommRing A] [IsLocalRing A],
    (IsLocalRing.maximalIdeal A).FG →
    IsNoetherianRing (AdicCompletion (IsLocalRing.maximalIdeal A) A) →
    Module.FaithfullyFlat A (AdicCompletion (IsLocalRing.maximalIdeal A) A) →
    IsNoetherianRing A := by sorry

end OMA.S_mo_199057
