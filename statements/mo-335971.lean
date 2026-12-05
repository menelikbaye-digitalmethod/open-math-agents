import Mathlib

/-! # Theorem from Deformation Theory
https://mathoverflow.net/questions/335971

On a Jacobian chart, the chosen maximal minor of the lifted equations is a unit on the special fibre. -/
namespace OMA.S_mo_335971

theorem main : ∀ (B A : Type*) [CommRing B] [CommRing A] [Algebra B A]
    (I : Ideal B) (hI : I ^ 2 = ⊥) (n r : ℕ)
    (P : Algebra.PreSubmersivePresentation B A (Fin n) (Fin r)),
    IsUnit (Ideal.Quotient.mk (I.map (algebraMap B A)) P.jacobian) → Module.Flat B A := by sorry

end OMA.S_mo_335971
