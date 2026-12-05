import Mathlib

/-!
# OEIS A039654: iterating sigma(x) - 1 from any n ≥ 2 reaches a prime

Source: https://oeis.org/A039654 (OEIS Foundation, CC BY-SA 4.0).

Entry: a(n) = prime reached by iterating f(x) = sigma(x)-1 starting at n, or -1 if no prime is
ever reached (offset 2, data 2, 3, 11, 5, 11, 7, 23, 71, 17, ...).

Conjecture (attributed by Guy (2004) to Erdős; the entry says it appears nearly certain that a
prime is always reached for n > 1): for every n ≥ 2 the iteration reaches a prime, i.e. no
term is -1.

Formalization notes:
* sigma is the sum of divisors `ArithmeticFunction.sigma 1`; since sigma(x) ≥ 1 for x ≥ 1, the
  natural-number subtraction in f(x) = sigma(x) - 1 is exact on the orbit.
* A prime p is a fixed point of f (sigma(p) = p + 1), so reaching a prime means some iterate
  f^[k] n is prime.
-/

namespace OMA.S_oeis_a039654

open ArithmeticFunction

/-- The map f(x) = sigma(x) - 1. -/
def f (x : ℕ) : ℕ := sigma 1 x - 1

/-- For every n ≥ 2 some iterate of f starting at n is prime. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∃ k : ℕ, (f^[k] n).Prime := by
  sorry

end OMA.S_oeis_a039654
