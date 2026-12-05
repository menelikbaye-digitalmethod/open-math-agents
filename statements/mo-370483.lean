import Mathlib

/-!
# Product decompositions and maps from the square of the initial object

Source: https://mathoverflow.net/questions/370483

The question associates to each ordered product decomposition of an object `A` a map
from the square of the initial object to `A`. It asks for a natural category where
this map on decompositions can fail to be a bijection.

Formalization notes:
* We answer the existence question by asking for a failure of surjectivity in the
  category `RingCat` of unital rings, where multiplication may be noncommutative.
* The initial object is the integer ring. Its square is the componentwise product
  `ℤ × ℤ`. The unique maps from `ℤ` into the two factors are integer casts.
* An ordered product decomposition is represented by a ring equivalence
  `A ≃+* B × C`. Passing to isomorphism classes of product diagrams leaves the
  existence of a decomposition inducing a given map unchanged.
* Composing the map induced by a decomposition with the ring equivalence gives
  the pair of integer casts on the corresponding coordinates. The predicate
  `ComesFromDecomposition` expresses this condition.
-/

namespace OMA.S_mo_370483

def ComesFromDecomposition {A : RingCat.{0}} (f : ℤ × ℤ →+* A) : Prop :=
  ∃ (B C : RingCat.{0}) (e : A ≃+* B × C),
    ∀ z : ℤ × ℤ, e (f z) = ((z.1 : B), (z.2 : C))

theorem main : ∃ (A : RingCat.{0}) (f : ℤ × ℤ →+* A), ¬ ComesFromDecomposition f := by
  sorry

end OMA.S_mo_370483
