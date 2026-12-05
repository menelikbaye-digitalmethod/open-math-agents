import Mathlib

/-!
# OEIS A373560: converse conjecture

Source: https://oeis.org/A373560
Credit: @max-otc

A373560(n) is the smallest multiple of prime(n)^2 that starts a run of 5 consecutive integers with 6 divisors, or -1 if there is none.
The comment says a(n) = -1 when prime(n) is not in A001132 (primes congruent to 1 or 7 mod 8). The conjecture is the converse: a(n) = -1 only if prime(n) is not in A001132.
Equivalently, for every prime p congruent to 1 or 7 mod 8, some multiple m of p^2 has m, m+1, ..., m+4 each with exactly 6 divisors.
Conventions: the claim is stated as an existence statement, so the sequence itself is not defined, and the 'smallest' part is irrelevant to whether a(n) = -1.
-/

namespace OMA.S_oeis_a373560

/-- For every prime `p` with `p % 8 = 1` or `p % 8 = 7`, there is a multiple `m` of `p^2`
such that `m, m+1, ..., m+4` each have exactly 6 divisors. -/
theorem main : ∀ p : ℕ, p.Prime → (p % 8 = 1 ∨ p % 8 = 7) →
    ∃ m : ℕ, p ^ 2 ∣ m ∧ ∀ i : ℕ, i < 5 → (m + i).divisors.card = 6 := by
  sorry

end OMA.S_oeis_a373560
