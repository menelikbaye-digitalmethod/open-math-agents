import Mathlib

/-!
# A357678: k equal to the integer log of k plus its digit reversal

Source: https://oeis.org/A357678
Credit: @jarrettbranch

A357678 lists the numbers `k` equal to the integer log (sum of prime factors with multiplicity) of
the sum of `k` and its digit reversal: `8, 17, 107`. The entry records: *10^n + 7 is a term if
10^n + 1 is prime, however that is conjectured to occur only for n = 0, 1 and 2.* It adds that all
terms have the form `10^n + 7`, so the terms from `a(2)` on correspond to generalized Fermat
primes in base 10.

Conventions:
* `main` states the conjecture quoted: `10^n + 1` is prime only for `n = 0, 1, 2` (the primes
  `2, 11, 101`).
-/

namespace OMA.S_oeis_a357678

/-- The conjecture recorded in OEIS A357678: `10^n + 1` is prime exactly for `n = 0, 1, 2`. -/
theorem main : {n : ℕ | (10 ^ n + 1).Prime} = {0, 1, 2} := by
  sorry

end OMA.S_oeis_a357678
