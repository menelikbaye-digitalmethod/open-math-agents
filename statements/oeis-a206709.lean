import Mathlib

/-!
# A206709: Number of primes of the form b^2 + 1 for b <= 10^n.

Source: https://oeis.org/A206709
Credit: @prbuckley

A comment of Michel Lagneau (the author of the entry) conjectures that the number
of primes of the form b^2 + 1 and less than n is asymptotic to 3*n/(4*log(n)),
with log the natural logarithm. The numerical examples in the entry compare the
count of such primes for b ≤ N with 3*N/(4*log(N)) (e.g. 112 such primes for
b ≤ 10^3, against 3*10^3/(4*log(10^3)) ≈ 108.573), so the intended count is
the number of integers b with 1 ≤ b ≤ n for which b^2 + 1 is prime (the case
b = 0 gives 1, which is not prime). The listed sequence a(n) itself is this
count at n = 10^n, which does not appear in the conjecture.
-/

namespace OMA.S_oeis_a206709

open Filter Asymptotics

/-- The number of integers `b` with `1 ≤ b ≤ n` such that `b^2 + 1` is prime. -/
def countPrimesOfFormSquareAddOne (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun b => (b ^ 2 + 1).Prime)).card

/-- This count is asymptotic to `3*n / (4*log n)`. -/
theorem main :
    (fun n : ℕ => (countPrimesOfFormSquareAddOne n : ℝ))
      ~[atTop] fun n : ℕ => (3 * n : ℝ) / (4 * Real.log n) := by
  sorry

end OMA.S_oeis_a206709
