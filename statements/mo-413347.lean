import Mathlib

/-!
# A polynomial-closed class of noncommutative rings with property (P)

Source: https://mathoverflow.net/questions/413347

Part (ii) asks for a class of noncommutative rings closed under univariate polynomial
extensions in which every nonunit belongs to a completely prime two-sided ideal.

Formalization notes

* Rings are associative and unital and are bundled as `RingCat`. The class is required
  to be nonempty and each member has a pair of noncommuting elements.
* The ideal is two-sided. Excluding the identity makes it proper. Complete primality
  says that membership of a product forces membership of one of the factors.
* `Polynomial R` adjoins one central variable over the possibly noncommutative ring `R`.
-/

namespace OMA.S_mo_413347

universe u

def PropertyP (R : Type u) [Ring R] : Prop :=
  ∀ a : R, ¬ IsUnit a → ∃ I : TwoSidedIdeal R,
    a ∈ I ∧ (1 : R) ∉ I ∧ ∀ x y : R, x * y ∈ I → x ∈ I ∨ y ∈ I

theorem main : ∃ C : Set RingCat.{u}, C.Nonempty ∧
    ∀ R ∈ C, (∃ x y : R, x * y ≠ y * x) ∧ PropertyP R ∧ RingCat.of (Polynomial R) ∈ C := by
  sorry

end OMA.S_mo_413347
