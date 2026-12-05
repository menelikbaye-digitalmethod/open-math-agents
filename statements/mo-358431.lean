import Mathlib

/-!
# Jacobian of the corrected Fenchel–Nielsen coordinate change

Source: https://mathoverflow.net/questions/358431
Credit: @harryxo

For a one-holed torus the question asks about invariance of
dℓ ∧ dτ under the change of length and twist coordinates. The answer
supplies a corrected coordinate change and checks that its determinant is 1.

Formalization notes:
* We use the corrected formulas from the answer in its positive twist
  branch, with ℓ₀, ℓ and τ positive. This includes the posted choice ℓ₀ = 1.
* Put k = (1 + cosh(ℓ₀/2))/2 and let a denote cosh(ℓ′/2).
  Substituting cosh(ℓ) = 1 + 2 sinh(ℓ/2)² gives the expression for a below.
  In the formula for the twist, dividing the numerator and denominator of
  the ratio under the square root by 2 sinh(ℓ/2)² gives a² - 1 and
  a² - 1 + k. We take the quotient of the two positive square roots.
* The determinant is written directly using the four coordinate derivatives
  in coordinate order (ℓ, τ). A disproof would exhibit positive parameters
  where that determinant differs from 1.
-/

namespace OMA.S_mo_358431

noncomputable def lengthArgument (k ell tau : ℝ) : ℝ :=
  Real.cosh (tau / 2) * Real.sqrt (Real.sinh (ell / 2) ^ 2 + k) /
    Real.sinh (ell / 2)

noncomputable def twistScale (k a : ℝ) : ℝ :=
  Real.sqrt (a ^ 2 - 1) / Real.sqrt (a ^ 2 - 1 + k)

noncomputable def newLength (k ell tau : ℝ) : ℝ :=
  2 * Real.arcosh (lengthArgument k ell tau)

noncomputable def newTwist (k ell tau : ℝ) : ℝ :=
  -2 * Real.arcosh (Real.cosh (ell / 2) * twistScale k (lengthArgument k ell tau))

theorem main : ∀ ell₀ ell tau : ℝ, 0 < ell₀ → 0 < ell → 0 < tau →
    let k := (1 + Real.cosh (ell₀ / 2)) / 2
    deriv (fun x ↦ newLength k x tau) ell * deriv (fun y ↦ newTwist k ell y) tau -
      deriv (fun y ↦ newLength k ell y) tau * deriv (fun x ↦ newTwist k x tau) ell = 1 := by
  sorry

end OMA.S_mo_358431
