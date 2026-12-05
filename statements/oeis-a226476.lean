import Mathlib

/-!
# A226476: infinitely many multiply-perfect numbers

Source: https://oeis.org/A226476
Credit: @eltociear

A226476 keeps those n for which some tail of the reciprocals of its divisors, taken from the
largest divisor down, adds up to an integer.

The source states, in its COMMENTS section:

  q = 2 if n = 1, 6, 28, 120, 496, 672, 8128, ... is a multiply-perfect number (see A007691
  where it is conjectured that this sequence is infinite), which would imply that this
  sequence is also infinite because A007691 is a subsequence.

The conjecture the entry cites is that there are infinitely many multiply-perfect numbers,
that is, numbers n > 1 with n dividing sigma(n), the sum of their divisors; the entry uses it
to conclude that its own sequence is infinite. The statement below is that cited conjecture,
with sigma written as the sum over the divisors of n.

The bound 1 < n leaves out 1, which divides sigma(1) = 1 without being multiply-perfect; the
source's list 6, 28, 120, 496, 672, 8128, ... is exactly the beginning of the numbers the
statement describes (6 = 1+2+3+6, 28 = 1+2+4+7+14+28 = 2*28), and n = 1 is listed only
because of the entry's convention q = 2 for n = 1.

Check that the statement is not trivially false: a divisor-sum run here finds the
multiply-perfect numbers below 10^7, among them 6, 28, 120, 496, 672, 8128, 523776, and
they agree with the source's list.
-/

namespace OMA.S_oeis_a226476

def sumDivisors (n : ℕ) : ℕ := (Nat.divisors n).sum (fun d => d)

theorem main : {n : ℕ | 1 < n ∧ n ∣ sumDivisors n}.Infinite := by
  sorry

end OMA.S_oeis_a226476
