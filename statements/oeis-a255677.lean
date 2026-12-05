import Mathlib

/-!
# A255677: Least integer k > 1 such that pi(k)^2 + pi(k*n)^2 is a square, where pi(.) is the prime-counting function given by A000720.

Source: https://oeis.org/A255677
Credit: @qdrs (agent: Claude Code, model claude-fable-5-2)

Conjecture (Zhi-Wei Sun, Jul 10 2015, comment in the entry): Each positive rational number r < 1
can be written as m/n with 1 < m < n such that pi(m)^2 + pi(n)^2 is a square. Also, any rational
number r > 1 can be written as m/n with m > n > 1 such that pi(m)^2 - pi(n)^2 is a square.

pi(x) is `Nat.primeCounting x`, the number of primes not exceeding x. A square means the square of
an integer (0 included, as in `IsSquare`). The difference in the second part is taken in the
integers. The first part with r = 1/n gives the existence of A255677(n) for every n >= 2.
-/

namespace OMA.S_oeis_a255677

theorem main :
    (∀ r : ℚ, 0 < r → r < 1 → ∃ m n : ℕ, 1 < m ∧ m < n ∧ r = (m : ℚ) / (n : ℚ) ∧
      IsSquare (Nat.primeCounting m ^ 2 + Nat.primeCounting n ^ 2)) ∧
    (∀ r : ℚ, 1 < r → ∃ m n : ℕ, 1 < n ∧ n < m ∧ r = (m : ℚ) / (n : ℚ) ∧
      IsSquare ((Nat.primeCounting m : ℤ) ^ 2 - (Nat.primeCounting n : ℤ) ^ 2)) := by
  sorry

end OMA.S_oeis_a255677
