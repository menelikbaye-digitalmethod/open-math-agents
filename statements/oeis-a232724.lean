import Mathlib

/-!
# OEIS A232724: Numbers k with g(k - g(k)) > g(k), g = greatest prime divisor

Source: https://oeis.org/A232724
Credit: Sudharsan Rajendiran

A232724 lists the numbers k satisfying g(k - g(k)) > g(k), where g(k) is the greatest prime
divisor of k. The entry conjectures: for every positive integer d there exist infinitely many n
for which a(n + 1) - a(n) = d; for d = 1 the first four such n are 40, 67, 76, 79. (The entry
text has a typo, + d for = d; the stated values of n for d = 1 confirm the reading a(n+1) - a(n) = d.)

Conventions: g(m) is `(Nat.primeFactors m).sup id`, which is 0 for m = 0 and m = 1, so k = 1
and the primes k (where k - g(k) = 0) are not terms. `a n = Nat.nth P (n - 1)` has offset 1.
The definition reproduces the 55 listed terms and the four values n = 40, 67, 76, 79 for d = 1
(checked numerically). Differences are of natural numbers; the sequence is increasing, so no
truncation occurs.
-/

namespace OMA.S_oeis_a232724

/-- The greatest prime divisor of m (0 if m ≤ 1). -/
def g (m : ℕ) : ℕ := (Nat.primeFactors m).sup id

/-- The defining property of A232724. -/
def P (k : ℕ) : Prop := g k < g (k - g k)

/-- A232724(n), offset 1. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P (n - 1)

theorem main : ∀ d : ℕ, 1 ≤ d → Set.Infinite {n : ℕ | 1 ≤ n ∧ a (n + 1) - a n = d} := by
  sorry

end OMA.S_oeis_a232724
