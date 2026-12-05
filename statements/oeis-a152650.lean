import Mathlib

/-!
# OEIS A152650: real-rootedness of the polynomials P(n, x)

Source: https://oeis.org/A152650
Credit: Sudharsan Rajendiran

A152650 is the triangle of numerators of the coefficients `c(n, k) = [x^k] P(n, x)` of the
polynomials defined by `P(0, x) = u(0)` and `P(n, x) = u(n) + x Sum_{i=0..n-1} u(i) P(n-i-1, x)`,
with `u(i) = 1/i!`. Jean-François Alcover conjectured (Oct 2012) that all roots of `P(n, x)` are
real (hence negative). We state the real-rootedness: every complex root of every `P(n, x)` has
imaginary part `0`.

Conventions: `P n` is a polynomial over `ℚ`; its complex roots are the `z : ℂ` with
`Polynomial.aeval z (P n) = 0`.
-/

namespace OMA.S_oeis_a152650

open Polynomial

/-- The polynomials `P(n, x)`: `P(0, x) = 1` and
`P(n+1, x) = 1/(n+1)! + x Sum_{i=0..n} (1/i!) P(n-i, x)`. -/
noncomputable def P : ℕ → ℚ[X]
  | 0 => C 1
  | n + 1 =>
    C (1 / ((n + 1).factorial : ℚ)) +
      X * ∑ i : Fin (n + 1), C (1 / ((i : ℕ).factorial : ℚ)) * P (n - i)
termination_by n => n
decreasing_by omega

theorem main : ∀ n : ℕ, ∀ z : ℂ, aeval z (P n) = 0 → z.im = 0 := by
  sorry

end OMA.S_oeis_a152650
