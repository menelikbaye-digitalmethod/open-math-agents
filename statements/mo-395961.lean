import Mathlib.Algebra.Polynomial.Derivative

/-!
# The exponential derivative operator

Source: https://mathoverflow.net/questions/395961
Credit: @yhay81

The question asks how to expand `exp[-x (d/dx)² + d/dx] f(x)`. Two comments note algebraic
identities for the operators involved: "It's worth to notice that
`[-x (d/dx)² + d/dx]² = x² (d/dx)⁴`", and "if we denote `A = d/dx` and `B = -x (d/dx)²`, then
we have the specific algebra `[A, B] = -A²`".

Stated here: both identities, as identities of differential operators acting on polynomials
`p` over a commutative ring `R`, with `d/dx` the formal derivative `Polynomial.derivative` and
`x` multiplication by `X`: with `D = d/dx`, `L p = -X · D(D p) + D p` and `B p = -X · D(D p)`,
`L (L p) = X² · D⁴ p` and `D (B p) - B (D p) = -D (D p)`. (Over `ℝ`, a differential operator
with polynomial coefficients is determined by its action on polynomials.)

Not stated here: the question itself (an expansion of the exponential of the operator) and the
remarks on well-posedness.
-/

namespace OMA.S_mo_395961

open Polynomial

/-- The operator `-x (d/dx)² + d/dx` on polynomials. -/
noncomputable def L {R : Type} [CommRing R] (p : R[X]) : R[X] :=
  -(X * derivative (derivative p)) + derivative p

/-- The operator `B = -x (d/dx)²` on polynomials. -/
noncomputable def B {R : Type} [CommRing R] (p : R[X]) : R[X] :=
  -(X * derivative (derivative p))

/-- `L² = x² D⁴` and `[D, B] = -D²`. -/
theorem main :
    ∀ (R : Type) [CommRing R] (p : R[X]),
      L (L p) = X ^ 2 * derivative (derivative (derivative (derivative p))) ∧
        derivative (B p) - B (derivative p) = -derivative (derivative p) := by
  sorry

end OMA.S_mo_395961
