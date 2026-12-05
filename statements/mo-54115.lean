import Mathlib

namespace OMA.S_mo_54115

/-- If `A`, `B` and `C` are discrete valuation rings and `C → A`, `C → B` are local ring maps,
is the tensor product `A ⊗_C B` a local ring? -/
theorem main :
    ∀ (C A B : Type) [CommRing C] [IsDomain C] [IsDiscreteValuationRing C]
      [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
      [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
      [Algebra C A] [Algebra C B],
      IsLocalHom (algebraMap C A) → IsLocalHom (algebraMap C B) →
        IsLocalRing (TensorProduct C A B) := by
  sorry

end OMA.S_mo_54115
