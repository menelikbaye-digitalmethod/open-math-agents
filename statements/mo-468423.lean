import Mathlib

/-!
# The involutive structure on a division ring

Source: https://mathoverflow.net/questions/468423
Credit: @zarnab222-dev

For a division ring F with the involution i(x) = 1 - x, the source remarks: The operations of
multiplication and involution uniquely determine the operation of addition (via
x - y = x i(x^(-1) y) for x nonzero, -y being the unique element not of this form, and x + y = x - (-y)).
This states that remark in transport form: if F and G are division rings and e : F -> G is a
bijection that preserves multiplication and commutes with the involutions, e(1 - x) = 1 - e(x),
then e preserves addition. Taking for G the same set with a second division ring structure having
the same multiplication and involution and e the identity gives the uniqueness of the addition.
-/

namespace OMA.S_mo_468423

theorem main : ∀ (F G : Type) [DivisionRing F] [DivisionRing G] (e : F ≃ G),
    (∀ x y, e (x * y) = e x * e y) → (∀ x, e (1 - x) = 1 - e x) →
    ∀ x y, e (x + y) = e x + e y := by
  sorry

end OMA.S_mo_468423
