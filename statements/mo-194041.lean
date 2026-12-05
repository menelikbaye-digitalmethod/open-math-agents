import Mathlib

/-!
# A symmetric rational basis of the field of rational functions in two variables

Source: https://mathoverflow.net/questions/194041
Credit: @marcusbuffett

The interchange of the two variables acts on the fraction field of the
two-variable polynomial ring. The question asks for a rational vector-space
basis that this action permutes.
-/

namespace OMA.S_mo_194041

abbrev PolyXY := MvPolynomial (Fin 2) ℚ
def RatXY := FractionRing PolyXY

noncomputable instance : Field RatXY := inferInstanceAs (Field (FractionRing PolyXY))
instance : CharZero RatXY := inferInstanceAs (CharZero (FractionRing PolyXY))
noncomputable instance : Algebra PolyXY RatXY :=
  inferInstanceAs (Algebra PolyXY (FractionRing PolyXY))
instance : IsFractionRing PolyXY RatXY := inferInstanceAs (IsFractionRing PolyXY (FractionRing PolyXY))

noncomputable def swapXY : RatXY ≃ₐ[ℚ] RatXY :=
  IsFractionRing.algEquivOfAlgEquiv (MvPolynomial.renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1))

theorem main : ∃ (I : Type) (b : Module.Basis I ℚ RatXY) (π : Equiv.Perm I),
    ∀ i, swapXY (b i) = b (π i) := by sorry

end OMA.S_mo_194041
