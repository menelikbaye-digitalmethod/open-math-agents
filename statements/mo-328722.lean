import Mathlib

/-!
# Solving a Fredholm integral equation in Lp

Source: https://mathoverflow.net/questions/328722
Credit: @harryxo

For a finite interval with endpoints a < b, the question asks which real λ admit
an Lp solution of f(x) - λ ∫ₐᵇ exp(x - y) f(y) dy = 1 with 1 ≤ p ≤ ∞.

`main` states that a solution exists exactly when λ differs from 1 / (b - a).
A disproof would exhibit parameters for which this classification fails.

Formalization notes
* The interval has positive length, as in the integral equation on (a, b).
* Lebesgue measure restricted to `Set.Ioo a b` models the Lp space, with `MemLp`
  applied to a function representative. The exponent is an extended nonnegative
  real and includes infinity.
* The equation holds almost everywhere on the interval, as appropriate for Lp.
  The integral is over the same open interval because its endpoints have measure zero.
* The proposed solution in the source has a continuous representative. Its coefficient
  reduces to the scalar equation whose only exceptional parameter is 1 / (b - a).
-/

open MeasureTheory Set

namespace OMA.S_mo_328722

theorem main : ∀ (a b lam : ℝ) (p : ENNReal), a < b → 1 ≤ p →
    ((∃ f : ℝ → ℝ, MemLp f p (volume.restrict (Ioo a b)) ∧
      ∀ᵐ x ∂(volume.restrict (Ioo a b)),
        f x - lam * (∫ y in Ioo a b, Real.exp (x - y) * f y) = 1) ↔
    lam ≠ 1 / (b - a)) := by
  sorry

end OMA.S_mo_328722
