import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Complex.Basic

/-!
# Is this FFT algorithm known?

Source: https://mathoverflow.net/questions/434656
Credit: @yhay81

The question describes a polynomial multiplication algorithm built on "folds": for a polynomial
`P` known modulo `x^(2n) - ω` (`ω` a nonzero complex number), its two folds are
`P₁ = P mod (x^n + √ω)` and `P₂ = P mod (x^n - √ω)`. It says: note that this folding operation
is invertible; from `P mod (x^n + √ω)` and `P mod (x^n - √ω)` one can unfold them into
`P mod (x^(2n) - ω)`.

That invertibility is stated here: with `s = √ω ≠ 0` (any square root; `ω = s^2`) and `n ≥ 1`,
two complex polynomials with the same two folds have the same remainder modulo `x^(2n) - s^2`.
(`%ₘ` is the remainder of division by a monic polynomial.)

Not stated here: the explicit unfolding by sums and differences, the `O(n log n)` complexity
claim, and the question itself (whether the algorithm is known).
-/

namespace OMA.S_mo_434656

open Polynomial

/-- The two folds determine `P mod (x^(2n) - ω)`. -/
theorem main :
    ∀ (n : ℕ) (s : ℂ), 0 < n → s ≠ 0 → ∀ P Q : ℂ[X],
      P %ₘ (X ^ n + C s) = Q %ₘ (X ^ n + C s) →
      P %ₘ (X ^ n - C s) = Q %ₘ (X ^ n - C s) →
      P %ₘ (X ^ (2 * n) - C (s ^ 2)) = Q %ₘ (X ^ (2 * n) - C (s ^ 2)) := by
  sorry

end OMA.S_mo_434656
