import Mathlib

/-!
# Double commutant of compact operators

Source: https://mathoverflow.net/questions/396347

The question asks: let `X` be a (complex) Banach space and `K : X → X` a nonzero compact
operator, with `C(K)` denoting the commutant of `K` (the algebra of bounded linear operators
commuting with `K`) and `C²(K) := C(C(K))`. For every `T ∈ C²(K)` that is not a scalar
multiple of the identity, does `C²(T)` also contain a nonzero compact operator?

This file formalizes the negative answer: there exist a complex Banach space `X`, a nonzero
compact operator `K : X →L[ℂ] X`, and an operator `T ∈ doubleCommutant K` that is not a
scalar multiple of the identity, such that `doubleCommutant T` contains no nonzero compact
operator.
-/

namespace OMA.S_mo_396347

/-- The commutant of a bounded linear operator `A` on `X`. -/
def commutant {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (A : X →L[ℂ] X) :
    Set (X →L[ℂ] X) :=
  {S : X →L[ℂ] X | S.comp A = A.comp S}

/-- The double commutant of a bounded linear operator `A` on `X`. -/
def doubleCommutant {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (A : X →L[ℂ] X) :
    Set (X →L[ℂ] X) :=
  {T : X →L[ℂ] X | ∀ S ∈ commutant A, T.comp S = S.comp T}

/-- The answer to MathOverflow 396347 is negative: a non-scalar operator `T` in the double
commutant of a nonzero compact operator `K` need not have a nonzero compact operator in its
own double commutant `C²(T)`. -/
theorem main :
    ¬ ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
      (K : X →L[ℂ] X), K ≠ 0 → IsCompactOperator K →
      ∀ T : X →L[ℂ] X, T ∈ doubleCommutant K →
      (¬ ∃ c : ℂ, T = c • ContinuousLinearMap.id ℂ X) →
      ∃ C : X →L[ℂ] X, C ≠ 0 ∧ IsCompactOperator C ∧ C ∈ doubleCommutant T := by
  sorry

end OMA.S_mo_396347
