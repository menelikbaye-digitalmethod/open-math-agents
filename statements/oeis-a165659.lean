import Mathlib

/-!
# A165659: Numerators of A007504 divided by A033955, starting from the second term of A033955.

Source: https://oeis.org/A165659
Credit: @jsnider3

Formalizes the conjecture recorded in A165659 (and, in the same words, in its companion A165660 of
denominators): with the exception of the second term, 2 <= a(n)/A165660(n) < 3.

Conventions:
* `p k` is the k-th prime with p 1 = 2, i.e. `Nat.nth Nat.Prime (k - 1)`.
* A007504(n) = p 1 + ... + p n is the sum of the first n primes, and A033955(m) is the sum of the
  remainders of p m divided by p 1, ..., p (m - 1). Since a(n) and A165660(n) are the numerator and
  denominator of the same fraction, a(n)/A165660(n) is the rational number
  `ratio n = A007504(n) / A033955(n + 1)`. For instance ratio 1 = 2/1, ratio 2 = 5/3 (the exception),
  ratio 3 = 10/4 = 5/2 and ratio 4 = 17/8, matching the listed numerators 2, 5, 5, 17 and
  denominators 1, 3, 2, 8 (checked against the first 20 listed terms of both entries).
* Offsets are 1 for A165659 and A165660; the conjecture is stated for every n >= 1 other than n = 2.
  A033955(n + 1) is positive for n >= 1 (the remainder of p (n + 1) mod 2 is 1).
-/

namespace OMA.S_oeis_a165659

/-- The k-th prime, 1-indexed: p 1 = 2. -/
noncomputable def p (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- A007504(n)/A033955(n+1) = a(n)/A165660(n). -/
noncomputable def ratio (n : ℕ) : ℚ :=
  ((∑ k ∈ Finset.Icc 1 n, p k : ℕ) : ℚ) / ((∑ k ∈ Finset.Icc 1 n, p (n + 1) % p k : ℕ) : ℚ)

/-- The conjecture recorded in A165659: apart from the second term, 2 <= a(n)/A165660(n) < 3. -/
theorem main : ∀ n : ℕ, 1 ≤ n → n ≠ 2 → 2 ≤ ratio n ∧ ratio n < 3 := by
  sorry

end OMA.S_oeis_a165659
