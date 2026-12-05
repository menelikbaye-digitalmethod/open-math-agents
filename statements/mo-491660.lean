import Mathlib.ModelTheory.Algebra.Field.IsAlgClosed
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Rationality and stable rationality in first-order logic

Source: https://mathoverflow.net/questions/491660
Credit: @yhay81

To motivate its question, the source gives the following example: if `F` is the algebraic
closure of `ℚ` and `K` the algebraic closure of `ℚ(X)`, then "clearly `F` and `K` are elementary
equivalent but not isomorphic (for they do not have same transcendence degree over their prime
field)". That example is stated here: `F` and `K` satisfy the same first-order sentences in the
language of rings (each field is made a structure for that language in the standard way,
`FirstOrder.Ring.compatibleRingOfRing`), and there is no ring isomorphism between them.

Not stated here: the actual question, which asks about first-order characterizations of
rationality and stable rationality of function fields.
-/

namespace OMA.S_mo_491660

open FirstOrder

/-- The algebraic closures of `ℚ` and of `ℚ(X)` are elementarily equivalent in the language of
rings, but they are not isomorphic as rings. -/
theorem main :
    (letI := Ring.compatibleRingOfRing (AlgebraicClosure ℚ)
     letI := Ring.compatibleRingOfRing (AlgebraicClosure (RatFunc ℚ))
     Language.ElementarilyEquivalent Language.ring (AlgebraicClosure ℚ)
       (AlgebraicClosure (RatFunc ℚ))) ∧
    IsEmpty (AlgebraicClosure ℚ ≃+* AlgebraicClosure (RatFunc ℚ)) := by
  sorry

end OMA.S_mo_491660
