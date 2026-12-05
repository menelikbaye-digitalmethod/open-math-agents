import Mathlib

/-!
# OEIS A339640: Average of the primes around prime(n)^2 minus prime(n)^2

Source: https://oeis.org/A339640
Credit: Sudharsan Rajendiran

A339640(n) = (A062772(n) + A054270(n))/2 - A001248(n) (offset 1; data 0, 0, 1, 1, -1, 1, -1, 2, ...),
where A001248(n) = prime(n)^2, A062772(n) is the smallest prime greater than prime(n)^2 and A054270(n)
is the largest prime less than prime(n)^2. The entry conjectures that the partial sums of this
sequence are greater than or equal to zero.

Conventions: `prime n = Nat.nth Nat.Prime (n - 1)` is the n-th prime for `n ≥ 1`. The neighbouring
primes are `sInf` and `sSup` of the corresponding sets of primes (the second set is finite and
nonempty, as `3 < prime(n)^2`). Both neighbouring primes are odd, so the division by 2 (in `ℤ`) is
exact. The partial sums are `Sum_{n=1..N} a(n)` for every `N` (the empty sum `N = 0` is trivially 0).
-/

namespace OMA.S_oeis_a339640

/-- The n-th prime (offset 1). -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A062772(n): the smallest prime greater than prime(n)^2. -/
noncomputable def nextP (n : ℕ) : ℕ := sInf {r : ℕ | r.Prime ∧ prime n ^ 2 < r}

/-- A054270(n): the largest prime less than prime(n)^2. -/
noncomputable def prevP (n : ℕ) : ℕ := sSup {r : ℕ | r.Prime ∧ r < prime n ^ 2}

/-- A339640(n) = (A062772(n) + A054270(n))/2 - prime(n)^2. -/
noncomputable def a (n : ℕ) : ℤ :=
  ((nextP n : ℤ) + (prevP n : ℤ)) / 2 - (prime n : ℤ) ^ 2

theorem main : ∀ N : ℕ, 0 ≤ ∑ n ∈ Finset.Icc 1 N, a n := by
  sorry

end OMA.S_oeis_a339640
