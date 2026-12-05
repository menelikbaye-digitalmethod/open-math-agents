import Mathlib

/-!
# Laurent units modulo constants under inversion

Source: https://mathoverflow.net/questions/253149
Credit: @harryxo

The source asks for examples of a smooth quasi-projective complex variety
with an action of a finite abelian group for which the group of fixed
classes of invertible regular functions modulo constants is trivial.

Formalization notes:
* The example is the multiplicative group, the open subvariety of the
  affine line obtained by removing zero. Its coordinate ring is
  `LaurentPolynomial ℂ`.
* The cyclic group of order two acts by inversion of the coordinate.
  Its generator acts on the coordinate ring by `LaurentPolynomial.invert`.
* The first conjunct exhibits a nonconstant invertible regular function.
  A class is fixed by the action exactly when applying the generator to a
  representative multiplies it by a nonzero complex constant. The second
  conjunct says every such representative is a nonzero constant.
-/

namespace OMA.S_mo_253149

open LaurentPolynomial

theorem main :
    (∃ f : LaurentPolynomial ℂ, IsUnit f ∧ ∀ c : ℂ, f ≠ C c) ∧
    (∀ f : LaurentPolynomial ℂ, IsUnit f →
      (∃ c : ℂ, c ≠ 0 ∧ invert f = C c * f) →
      ∃ c : ℂ, c ≠ 0 ∧ f = C c) := by
  sorry

end OMA.S_mo_253149
