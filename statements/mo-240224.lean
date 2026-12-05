import Mathlib

/-! # Non-multiplicative Euler-Poincaré Characteristics
https://mathoverflow.net/questions/240224

We give the construction uniformly on the domain of any integer-valued motivic
measure. In the application `K` is the Grothendieck ring of varieties over a
finite field and `μ` is the rational-point measure recalled in the question.
The witness to failure of the product rule is the product of two unit classes
(the classes of Spec k).
-/
namespace OMA.S_mo_240224

theorem main : ∀ (K : Type*) [CommRing K] (μ : K →+* ℤ),
    ∃ χ : K →+ ℤ, (∀ x, χ x = 2 * μ x) ∧
      χ (1 * 1) ≠ χ 1 * χ 1 := by sorry

end OMA.S_mo_240224
