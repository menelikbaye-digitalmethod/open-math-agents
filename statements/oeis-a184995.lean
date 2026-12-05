import Mathlib

/-!
# A184995: Irregular triangle T, read by rows, in which row n lists the primes
# p ≤ n such that 2n − p is also prime.

Source: https://oeis.org/A184995
Credit: @prbuckley

A comment of Wolfdieter Lang (May 14 2016) says: the Goldbach conjecture states that
this irregular Goldbach triangle has in each row at least one entry (A045917(n) ≥ 1).
A045917(n) is the length of row n. The triangle is defined for n ≥ 2 (the first row
in the example is n = 2, listing the prime 2, since 2·2 − 2 = 2 is prime).

As in the formalizations of the companion Goldbach triangles A154723 and A154727,
this file states the existence claim itself: every row n ≥ 2 is nonempty, i.e. there
is a prime p ≤ n such that 2n − p is also prime. (If p + q = 2n with p, q prime,
one of p or q is ≤ n, so this is the usual binary Goldbach conjecture for every even
integer ≥ 4.) The full row-listing triangle is not restated as a theorem.
-/

namespace OMA.S_oeis_a184995

/-- Every row n ≥ 2 of the irregular Goldbach triangle A184995 is nonempty:
there is a prime p ≤ n such that 2n − p is also prime. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (2 * n - p).Prime := by
  sorry

end OMA.S_oeis_a184995
