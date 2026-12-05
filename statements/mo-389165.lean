import Mathlib

/-!
# When can a state on a C*-algebra descend to a quotient?

Source: https://mathoverflow.net/questions/389165

The question asks when a tracial state on a complex C*-algebra comes from a
state on its abelianization. The criterion is that the trace vanishes on
a(xy - yx) for every triple a, x, y. A disproof would separate this condition
from descent for some tracial state.

Formalization notes:
* A state is a continuous complex-linear functional of norm one that is
  nonnegative on every element of the form star x * x. The algebras may be nonunital.
* The supplied star algebra map to a commutative C*-algebra represents the
  abelianization quotient. Its kernel is the intersection of the closed two-sided
  ideals containing the commutators. Contractivity and arbitrarily close
  norm lifts express the quotient norm, and the latter also gives surjectivity.
* Descent asks for an actual state on the quotient whose composite with the
  quotient map is the supplied state.
-/

namespace OMA.S_mo_389165

open scoped ComplexOrder

def IsState {A : Type*} [NonUnitalCStarAlgebra A] (φ : A →L[ℂ] ℂ) : Prop :=
  ‖φ‖ = 1 ∧ ∀ x : A, 0 ≤ φ (star x * x)

def IsAbelianization {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCommCStarAlgebra B]
    (q : A →⋆ₙₐ[ℂ] B) : Prop :=
  (∀ a : A, ‖q a‖ ≤ ‖a‖) ∧
  (∀ (b : B) (ε : ℝ), 0 < ε → ∃ a : A, q a = b ∧ ‖a‖ ≤ ‖b‖ + ε) ∧
  ∀ a : A, q a = 0 ↔ ∀ I : Submodule ℂ A, IsClosed (I : Set A) →
    (∀ x y : A, y ∈ I → x * y ∈ I) →
    (∀ x y : A, y ∈ I → y * x ∈ I) →
    (∀ x y : A, x * y - y * x ∈ I) → a ∈ I

theorem main : ∀ {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCommCStarAlgebra B]
    (q : A →⋆ₙₐ[ℂ] B) (φ : A →L[ℂ] ℂ),
    IsAbelianization q → IsState φ → (∀ x y : A, φ (x * y) = φ (y * x)) →
    ((∃ ψ : B →L[ℂ] ℂ, IsState ψ ∧ ∀ a : A, ψ (q a) = φ a) ↔
      ∀ a x y : A, φ (a * (x * y - y * x)) = 0) := by
  sorry

end OMA.S_mo_389165
