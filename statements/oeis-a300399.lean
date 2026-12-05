import Mathlib

/-!
# OEIS A300399: primes ending in 7 among the first 10^n primes

Source: https://oeis.org/A300399
Credit: @max-otc

Claim: with a(n) the number of primes ending in 7 among the first 10^n primes, a(n+1)/a(n) tends to 10 as n tends to infinity.
Conventions: offset 1; the k-th prime (k from 0) is `Nat.nth Nat.Prime k`, so the first 10^n primes are indices k < 10^n. The limit is taken in ℝ.
-/

namespace OMA.S_oeis_a300399

/-- a(n) = number of primes ending in 7 among the first 10^n primes. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.range (10 ^ n)).filter (fun k => Nat.nth Nat.Prime k % 10 = 7)).card

theorem main : Filter.Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ)) Filter.atTop (nhds 10) := by
  sorry

end OMA.S_oeis_a300399
