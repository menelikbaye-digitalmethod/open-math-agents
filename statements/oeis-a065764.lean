import Mathlib

/-!
# A065764: sum of divisors of square numbers — 31 is the only prime occurring twice

Source: https://oeis.org/A065764
Credit: @ThomasRbr

A065764(k) = sigma(k^2) (offset 1: 1, 7, 13, 31, 31, 91, 57, 127, 121, ...). The entry records
(Bernard Schott, Jan 17 2021): "Subsequence of primes is A023195 \ {3}; also, 31 is the only known
prime to be twice in the data because 31 = sigma(16) = sigma(25) (see A119598 and Goormaghtigh
conjecture link)."

The conjecture stated here: 31 is the only prime that occurs (at least) twice in the sequence, i.e.
the set of primes p with p = sigma(a^2) = sigma(b^2) for two distinct positive integers a, b is
exactly {31}.

Formalization notes:
* `ArithmeticFunction.sigma 1 n` is the sum of the divisors of `n`; the terms are `sigma 1 (k ^ 2)`
  for `k ≥ 1`, which reproduces the listed data (checked by computer).
* "Twice in the data" is read as: two distinct indices a ≠ b with the same prime value.
* Context (not used in the statement): sigma(a^2) prime forces a = q^e with q prime, and then
  sigma(a^2) = (q^(2e+1) - 1)/(q - 1), so a second occurrence is a solution of Goormaghtigh's
  equation with odd exponents; its known solutions are 31 and 8191 = (90^3 - 1)/89, and 90 is not a
  prime power. A computer search found no other prime occurring twice for all k ≤ 200000 and for all
  prime powers k ≤ 10^7.
-/

namespace OMA.S_oeis_a065764

/-- 31 is the only prime occurring twice in A065764. -/
theorem main :
    {p : ℕ | p.Prime ∧ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ≠ b ∧
      ArithmeticFunction.sigma 1 (a ^ 2) = p ∧ ArithmeticFunction.sigma 1 (b ^ 2) = p} =
      ({31} : Set ℕ) := by
  sorry

end OMA.S_oeis_a065764
