import Mathlib

/-!
# OEIS A348033: unitary divisors d of n with sigma(d) d = n, at superperfect numbers

Source: https://oeis.org/A348033
Credit: Sudharsan Rajendiran

A348033(n) (offset 1) is the number of unitary divisors `d` of `n` (`d ∣ n` and
`gcd(d, n/d) = 1`) such that `sigma(d) * d = n`. The entry conjectures that `a(x) = 0` for all
terms `x > 1` of A019278, the superperfect numbers (`sigma(sigma(x)) = 2x`).

Conventions: `sigma` is `ArithmeticFunction.sigma 1`; `a n` is the cardinality of the filtered
divisor set.
-/

namespace OMA.S_oeis_a348033

open ArithmeticFunction

/-- A348033(n): the number of unitary divisors `d` of `n` with `sigma(d) * d = n`. -/
def a (n : ℕ) : ℕ :=
  (n.divisors.filter (fun d => Nat.Coprime d (n / d) ∧ sigma 1 d * d = n)).card

theorem main : ∀ x : ℕ, 1 < x → sigma 1 (sigma 1 x) = 2 * x → a x = 0 := by
  sorry

end OMA.S_oeis_a348033
