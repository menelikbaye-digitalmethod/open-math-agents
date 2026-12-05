import Mathlib

/-!
# A290203: two primes dividing every nontrivial binomial coefficient of m

Source: https://oeis.org/A290203
Credit: @jarrettbranch

A290203 lists the numbers `m` whose greatest prime power divisor `d` is smaller than the difference
between `m` and the largest prime smaller than `m`. The entry records: *It is conjectured that for
all integers m there exist two primes p and r such that all the binomial coefficients (m,k) with
1 <= k <= m-1 are divisible by either p or r.* (It notes that Lucas's theorem proves this for the
`m` outside the sequence.)

Conventions:
* `m` ranges over the integers `m ≥ 2`, for which the range `1 ≤ k ≤ m - 1` is nonempty. (For
  `m ≤ 1` the statement is vacuous.)
* The primes `p` and `r` need not be distinct.
-/

namespace OMA.S_oeis_a290203

/-- OEIS A290203 conjecture: for every `m ≥ 2` there are primes `p, r` such that each binomial
coefficient `C(m, k)`, `1 ≤ k ≤ m - 1`, is divisible by `p` or by `r`. -/
theorem main : ∀ m : ℕ, 2 ≤ m → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ m - 1 → p ∣ m.choose k ∨ r ∣ m.choose k := by
  sorry

end OMA.S_oeis_a290203
