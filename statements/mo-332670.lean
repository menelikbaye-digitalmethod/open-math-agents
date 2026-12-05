import Mathlib

/-!
Source: https://mathoverflow.net/questions/332670

The torsion-free group ℤ already gives a counterexample. Its complex group
algebra is the Laurent polynomial ring. The coefficient of the identity in
v†av is the quadratic form of the left regular convolution operator on
finitely supported vectors. Nonnegativity there is equivalent to positivity
on ℓ² by density, since finitely supported convolution is bounded.

Positive coefficients means strictly positive real coefficients on the
support, with a nonzero multiplier.
-/

namespace OMA.S_mo_332670

noncomputable def dagger (a : LaurentPolynomial ℂ) : LaurentPolynomial ℂ :=
  AddMonoidAlgebra.mapRingHom ℤ (starRingEnd ℂ) (LaurentPolynomial.invert a)

def RegularPositive (a : LaurentPolynomial ℂ) : Prop :=
  ∀ v : LaurentPolynomial ℂ, 0 ≤ ((dagger v * a * v).coeff 0).re

def PositiveCoefficients (a : LaurentPolynomial ℂ) : Prop :=
  ∀ k ∈ a.coeff.support, 0 < (a.coeff k).re ∧ (a.coeff k).im = 0

theorem main :
    ∃ a : LaurentPolynomial ℂ, a ≠ 0 ∧ RegularPositive a ∧
      ∀ b : LaurentPolynomial ℂ, b ≠ 0 → ¬ PositiveCoefficients (dagger b * a * b) := by sorry

end OMA.S_mo_332670
