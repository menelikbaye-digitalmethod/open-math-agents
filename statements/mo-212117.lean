import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Writing the quotient of solutions of linear ODEs as the solution of a nonlinear ODE

Source: https://mathoverflow.net/questions/212117
Credit: @yhay81

The question asks for a polynomial-coefficient ODE satisfied by `F = A / B` when `A` and `B`
solve linear ODEs with polynomial coefficients, and works out the first-order case. A comment
says that the example works in some form also for linear systems: if `X' = A(t) X` and
`Y' = B(t) Y`, and `U := X Y⁻¹`, then `U' = A U - U B`. A follow-up comment says that `X` and
`Y` are square matrices and `Y⁻¹` is the inverse of `Y`.

That identity is stated here, pointwise, in any complete normed `ℝ`-algebra `R` (the square
real matrices with an operator norm are one): if `X` and `Y` have derivatives `A t * X t` and
`B t * Y t` at `t`, and `Y t` is invertible, then `U = X Y⁻¹` has derivative
`A t * U t - U t * B t` at `t`. `Ring.inverse` is the inverse of a unit.

Not stated here: the question itself (a nonlinear ODE for `A / B` in terms of the coefficient
polynomials) and the existence argument of the answer.
-/

namespace OMA.S_mo_212117

/-- If `X' = A X`, `Y' = B Y` and `Y t` is invertible, then `(X Y⁻¹)' = A (X Y⁻¹) - (X Y⁻¹) B`
at `t`. -/
theorem main :
    ∀ (R : Type) [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] (X Y A B : ℝ → R) (t : ℝ),
      HasDerivAt X (A t * X t) t → HasDerivAt Y (B t * Y t) t → IsUnit (Y t) →
        HasDerivAt (fun s => X s * Ring.inverse (Y s))
          (A t * (X t * Ring.inverse (Y t)) - X t * Ring.inverse (Y t) * B t) t := by
  sorry

end OMA.S_mo_212117
