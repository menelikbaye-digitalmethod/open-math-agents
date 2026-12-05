import Mathlib

/-!
# OEIS A087556: a prime concatenation of two numbers summing to n, unless 3 divides n

Source: https://oeis.org/A087556 (OEIS Foundation, CC BY-SA 4.0).

Entry: a(n) = smallest prime that is the concatenation of two numbers whose sum is n (offset 2,
data 11, 0, 13, 23, 0, 43, 17, ...). For example a(10) = 19: the partitions of 10 are (1,9),
(2,8), (3,7), (4,6), (5,5) and the primes obtained are 19, 37 and 73. So both orders of a pair
count (73 comes from 7 and 3), and the two numbers are positive.

Conjecture (from the entry): a(3k) = 0, and no other term is zero.

Formalization notes:
* `concat a b` is the decimal concatenation of a followed by b; `Nat.digits 10` lists digits
  from the least significant one, so the digits of b come first in the list.
* a(3k) = 0 is elementary (a concatenation has the digit sum of a + b); the conjecture is that
  every n ≥ 2 not divisible by 3 has a term.
-/

namespace OMA.S_oeis_a087556

/-- The decimal concatenation of `a` followed by `b`. -/
def concat (a b : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 b ++ Nat.digits 10 a)

/-- For every n ≥ 2 not divisible by 3, some concatenation of two positive numbers with sum n
is prime. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ¬ 3 ∣ n →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧ (concat a b).Prime := by
  sorry

end OMA.S_oeis_a087556
