import Mathlib

/-!
# From group ring to ring ring?

Source: https://mathoverflow.net/questions/463775
Credit: @marcusbuffett
-/

namespace OMA.S_mo_463775

open scoped BigOperators

/-- The second convolution on the additive group algebra of a ring. -/
noncomputable def square {R : Type*} [Ring R] (x y : AddMonoidAlgebra ℤ R) :
    AddMonoidAlgebra ℤ R :=
  AddMonoidAlgebra.ofCoeff
    ((MonoidAlgebra.ofCoeff x.coeff * MonoidAlgebra.ofCoeff y.coeff : MonoidAlgebra ℤ R).coeff)

/-- Distributivity of the second convolution over the first holds for basis
elements, but does not extend to arbitrary elements of the group algebra. -/
theorem main :
    (∀ (R : Type*) [Ring R] (r s t : R),
      let e := fun a : R => AddMonoidAlgebra.single a (1 : ℤ)
      (square (e r) (e s * e t) = square (e r) (e s) * square (e r) (e t)) ∧
      (square (e r * e s) (e t) = square (e r) (e t) * square (e s) (e t))) ∧
    (∃ x y z : AddMonoidAlgebra ℤ ℤ,
      square x (y * z) ≠ square x y * square x z) := by sorry

end OMA.S_mo_463775
