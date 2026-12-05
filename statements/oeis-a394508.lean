import Mathlib

/-!
# A394508: Antidiagonal sums of the iterated-prime table

Source: https://oeis.org/A394508
-- Credit: @julianibarz

Statement:
Write the primes in a column. Add new columns to the right, with each entry
being the prime whose index is the entry to its left. The sequence a(n) is
given by the antidiagonal sums.
Conjecture: a(n) is composite for n>1.

Conventions:
- Offset 1. prime m is the m-th prime with prime 1 = 2 (Nat.nth is zero
  indexed, hence m - 1).
- The table entry in row r, column c (both from 1) is T r c = prime^[c] r:
  column 1 is prime r, and each further column applies prime once more.
- a n = sum over k = 1..n of T k (n + 1 - k), the n-th antidiagonal, which is
  the OEIS formula Sum_{k=1..n} prime^(n-k+1)(k). Here k is at most n, so the
  natural-number subtraction n + 1 - k is exact.
- Composite is read as: at least 2 and not prime. All terms are at least 2.
- Checked: a 1..5 = 2, 6, 15, 40, 121 as in the OEIS data.
-/

namespace OMA.S_oeis_a394508

/-- The m-th prime, one indexed: prime 1 = 2. -/
noncomputable def prime (m : ℕ) : ℕ := Nat.nth Nat.Prime (m - 1)

/-- Table entry in row r, column c: the c-fold iterate of prime applied to r. -/
noncomputable def T (r c : ℕ) : ℕ := prime^[c] r

/-- A394508(n): the sum of the n-th antidiagonal of the table. -/
noncomputable def a (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, T k (n + 1 - k)

theorem main : ∀ n : ℕ, 1 < n → 2 ≤ a n ∧ ¬ (a n).Prime := by
  sorry

end OMA.S_oeis_a394508
