import Mathlib

/-!
# A174326: exactly one of 3^n ± 2^n is prime

Source: https://oeis.org/A174326
Credit: @jarrettbranch

A174326 lists the `n` for which exactly one of `3^n - 2^n` and `3^n + 2^n` is prime:
`0, 1, 3, 4, 5, 17, ...`. The entry records (Robert Israel): *If 3^n + 2^n is prime then n must be
a power of 2, and 3^n + 2^n is a generalized Fermat prime. It is conjectured that 3^n + 2^n is
prime only for n=1,2,4: see A082101.*

Conventions:
* `n` ranges over positive integers, as in A082101 (offset 1). For `n = 0`, `3^0 + 2^0 = 2` is
  prime, so the conjecture is read for `n ≥ 1`.
-/

namespace OMA.S_oeis_a174326

/-- The conjecture recorded in OEIS A174326: for `n ≥ 1`, `3^n + 2^n` is prime only for
`n = 1, 2, 4`. -/
theorem main : {n : ℕ | 1 ≤ n ∧ (3 ^ n + 2 ^ n).Prime} = {1, 2, 4} := by
  sorry

end OMA.S_oeis_a174326
