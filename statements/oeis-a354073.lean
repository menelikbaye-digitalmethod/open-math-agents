import Mathlib

/-!
# OEIS A354073: multiply-perfect numbers that are values of sigma

Source: https://oeis.org/A354073 (OEIS Foundation, CC BY-SA 4.0).

Entry: Multiply-perfect numbers that are the sum of the divisors of some
number (data 1, 6, 28, 120, 496, 672, 30240, ...; 28 = sigma(12)).

Conjecture (in the entry): 8128 is the only multiply-perfect number that is
not in this sequence.

Formalization notes:
* A multiply-perfect number (A007691) is m ≥ 1 with m ∣ sigma(m).
* "8128 is the only multiply-perfect number not in the sequence": a
  multiply-perfect m equals sigma(k) for some k ≥ 1 if and only if m ≠ 8128.
  (8128 is multiply-perfect, and it is not a value of sigma; that part is a
  finite check.)
* sigma(k) is `ArithmeticFunction.sigma 1 k`.
-/

namespace OMA.S_oeis_a354073

open ArithmeticFunction

/-- A multiply-perfect m is a value of sigma exactly when m ≠ 8128. -/
theorem main :
    ∀ m : ℕ, 0 < m → m ∣ sigma 1 m → ((∃ k : ℕ, 0 < k ∧ sigma 1 k = m) ↔ m ≠ 8128) := by
  sorry

end OMA.S_oeis_a354073
