import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Factorization of symmetric polynomials

Source: https://mathoverflow.net/questions/459632
Credit: @yhay81

The question states that, in the algebra `Λ₃` of symmetric polynomials in three variables over
`ℚ`, the element `s_(3) - s_(2,1) + s_(1,1,1)` (a combination of Schur polynomials) cannot be
written as a product of two non-trivial elements of `Λ₃`. A comment asks how this was shown,
and another notes that the element equals `x₁³ + x₂³ + x₃³`.

That claim is formalized here. The three Schur polynomials in three variables are written out
by their monomial expansions: `s_(3) = h₃` is the sum of all monomials of degree 3,
`s_(2,1) = Σ_{i ≠ j} xᵢ² xⱼ + 2 x₁x₂x₃`, and `s_(1,1,1) = x₁x₂x₃`. "Non-trivial" is read as
non-constant: if `f * g = s_(3) - s_(2,1) + s_(1,1,1)` with `f` and `g` symmetric, then `f` or
`g` has total degree `0`.

Not stated here: the question itself, a criterion in terms of the Schur coefficients for an
element of `Λₙ` to be a product.
-/

namespace OMA.S_mo_459632

open MvPolynomial

/-- The Schur polynomial `s_(3)` in three variables (the complete homogeneous `h₃`). -/
noncomputable def s3 : MvPolynomial (Fin 3) ℚ :=
  X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 + X 0 ^ 2 * X 1 + X 0 ^ 2 * X 2 + X 1 ^ 2 * X 0 +
    X 1 ^ 2 * X 2 + X 2 ^ 2 * X 0 + X 2 ^ 2 * X 1 + X 0 * X 1 * X 2

/-- The Schur polynomial `s_(2,1)` in three variables. -/
noncomputable def s21 : MvPolynomial (Fin 3) ℚ :=
  X 0 ^ 2 * X 1 + X 0 ^ 2 * X 2 + X 1 ^ 2 * X 0 + X 1 ^ 2 * X 2 + X 2 ^ 2 * X 0 +
    X 2 ^ 2 * X 1 + 2 * (X 0 * X 1 * X 2)

/-- The Schur polynomial `s_(1,1,1)` in three variables. -/
noncomputable def s111 : MvPolynomial (Fin 3) ℚ := X 0 * X 1 * X 2

/-- `s_(3) - s_(2,1) + s_(1,1,1)` is not a product of two non-constant symmetric
polynomials. -/
theorem main :
    ∀ f g : MvPolynomial (Fin 3) ℚ, f.IsSymmetric → g.IsSymmetric →
      f * g = s3 - s21 + s111 → f.totalDegree = 0 ∨ g.totalDegree = 0 := by
  sorry

end OMA.S_mo_459632
