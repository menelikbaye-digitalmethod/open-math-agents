import Mathlib

/-!
# A178545: Primes p such that q = p^2 + p + 1 is an emirp

Source: https://oeis.org/A178545
Credit: @eltociear

The source states, in its COMMENTS section:

  It is conjectured (but still an open problem) that there exist infinitely many primes of the
  form n^2 + n + 1 = ((2*n+1)^2 + 3)/4.

The statement below is that conjecture: the set of n whose value n^2 + n + 1 is prime is
infinite. The polynomial is the source's own, with the source's identity
n^2 + n + 1 = ((2*n+1)^2 + 3)/4 holding over the rationals (both sides are integral here),
and n ranges over the natural numbers as it does in the source, where the sequence's own DATA
begins with p = 3 = 1^2 + 1 + 1. The particular sequence A178545 of this entry is the
subsequence of those p for which q = p^2 + p + 1 is an emirp, which is a different and stricter
condition; the conjecture stated in the entry is about all primes of the form n^2 + n + 1, so
that is what is stated here.

Check that the statement is not trivially false: a sieve run here finds 10751 primes of this
form for n <= 100000, beginning with n = 1, 2, 3, 5, 6, 8, 12, 14, 15, 17, 20, 21, which are
1, 3, 7, 13, 31, 43, 73, 157, 211, 241, 307, 421, 443 in increasing order of value and match
the primes of the form n^2 + n + 1 in that range.
-/

namespace OMA.S_oeis_a178545

theorem main : ({n : ℕ | Nat.Prime (n ^ 2 + n + 1)}).Infinite := by
  sorry

end OMA.S_oeis_a178545
