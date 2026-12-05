import Mathlib

/-!
# An Euler product for ζ(3)

The question asks whether the identity
`ζ(3) = (2 π^4 / 315) * ∏_{n} (1 - 1 / (p_n - p_n^2))`
(product over all primes `p_n`) is known. This file formalizes exactly this identity:
the infinite product runs over all primes (as an unconditional product over the type
of primes, taken in `ℂ`), and `ζ` is the Riemann zeta function of Mathlib.

Source: https://mathoverflow.net/questions/71856
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_71856

theorem main : riemannZeta 3 =
    (2 * (Real.pi : ℂ) ^ 4 / 315) *
      ∏' p : Nat.Primes, (1 - 1 / ((p : ℂ) - (p : ℂ) ^ 2)) := by sorry

end OMA.S_mo_71856
