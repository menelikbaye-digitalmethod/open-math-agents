import Mathlib

/-! Source: https://mathoverflow.net/questions/372385 -/

namespace OMA.S_mo_372385

/-- The sum is prime or radical exactly when the image of one summand in the quotient by the other is prime or radical, respectively. -/
theorem main : ∀ (R : Type*) [CommRing R] (I J : Ideal R),
    (((I ⊔ J).IsPrime ↔ (J.map (Ideal.Quotient.mk I)).IsPrime) ∧
      ((I ⊔ J).IsRadical ↔ (J.map (Ideal.Quotient.mk I)).IsRadical)) := by sorry

end OMA.S_mo_372385
