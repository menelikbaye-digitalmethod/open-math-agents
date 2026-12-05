import Mathlib

/-!
# OEIS A380450: number of k such that prime(n) - primorial(k) is prime

Source: https://oeis.org/A380450
Credit: Sudharsan Rajendiran

A380450(n) (offset 1) is the number of integers `k >= 0` such that `prime(n) - primorial(k)` is
prime, where `primorial(k)` is the product of the first `k` primes (A002110, so `primorial(0) = 1`).
The entry states two conjectures: (A) each value occurs infinitely many times in the sequence;
(B) all natural numbers occur in the sequence. Both are stated here as a conjunction.

Conventions: `prime(n) = Nat.nth Nat.Prime (n - 1)` for `n >= 1`. Since `primorial(k) > k` for all
`k`, every admissible `k` is below `prime(n)`, so we count over `Finset.range (prime n)`; with
natural subtraction `prime(n) - primorial(k) = 0` (not prime) whenever `primorial(k) >= prime(n)`.
Taking `k = 0` into account (`primorial(0) = 1`) reproduces the data, e.g. `a(2) = 1` from `3 - 1 = 2`.
Natural numbers include `0` (which occurs: `a(1) = 0`). Value classes in (A) are over indices `m >= 1`.
-/

namespace OMA.S_oeis_a380450

/-- The `n`-th prime, 1-indexed: `prime 1 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- `primorial k`: the product of the first `k` primes (A002110), `primorial 0 = 1`. -/
noncomputable def primorial (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

/-- A380450(n): the number of `k >= 0` with `prime(n) - primorial(k)` prime. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.range (prime n)).filter fun k => (prime n - primorial k).Prime).card

theorem main :
    (∀ n : ℕ, 1 ≤ n → {m : ℕ | 1 ≤ m ∧ a m = a n}.Infinite) ∧
    (∀ v : ℕ, ∃ n : ℕ, 1 ≤ n ∧ a n = v) := by
  sorry

end OMA.S_oeis_a380450
