import Mathlib

/-!
# A176934: primes of the form 7^m + 10^m

Source: https://oeis.org/A176934
Credit: @jarrettbranch

A176934 lists the primes of the form `7^m + 10^m`: `2, 17, 149, 12401` (`m = 0, 1, 2, 4`). The
entry records: *Exponent m must be zero or a power of two ... It can be conjectured that no more
terms exist.*

Conventions:
* `m` ranges over the natural numbers (`m = 0` gives `2`). `main` states that the listed four
  primes are all the terms.
-/

namespace OMA.S_oeis_a176934

/-- OEIS A176934 conjecture: the only primes of the form `7^m + 10^m` are `2, 17, 149, 12401`. -/
theorem main : {q : ℕ | q.Prime ∧ ∃ m : ℕ, q = 7 ^ m + 10 ^ m} = {2, 17, 149, 12401} := by
  sorry

end OMA.S_oeis_a176934
