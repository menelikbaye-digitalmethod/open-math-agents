import Mathlib

/-!
# A119498: sign of the determinant of the n X n matrix of the first n^2 primes

Source: https://oeis.org/A119498
-- Credit: @julianibarz

Statement:
Consider the sign of A067276: determinant of n X n matrix containing the first n^2
primes in increasing order; then a(n) = 0 if negative and 1 if positive.
Conjecture: This sequence never cycles.

Conventions:
- Offset 1. For n >= 1, the matrix has entry prime(n*i + j + 1) in row i, column j
  (0-indexed rows and columns), i.e. the first n^2 primes filled row by row, as in the
  Mathematica program Partition[Array[Prime, n^2], n]. Here Nat.nth Nat.Prime 0 = 2.
- a(n) = 1 if the determinant is positive and 0 otherwise. The source notes the
  determinant is never 0, so 0 otherwise agrees with 0 if negative. The value at n = 0
  (empty matrix) is irrelevant: it is outside the offset and cannot affect cycling.
- Never cycles is read as: the sequence is not eventually periodic, i.e. there are no
  N and p > 0 with a(n + p) = a(n) for all n >= N. This is the usual meaning of a
  sequence (eventually) cycling; it also excludes pure periodicity.
-/

namespace OMA.S_oeis_a119498

/-- The n X n integer matrix whose entries are the first n^2 primes, row by row. -/
noncomputable def primeMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => (Nat.nth Nat.Prime (n * i.val + j.val) : ℤ)

/-- A119498: 1 if the determinant of `primeMatrix n` is positive, 0 otherwise. -/
noncomputable def a (n : ℕ) : ℕ :=
  if 0 < (primeMatrix n).det then 1 else 0

theorem main : ¬ ∃ N p : ℕ, 0 < p ∧ ∀ n : ℕ, N ≤ n → a (n + p) = a n := by
  sorry

end OMA.S_oeis_a119498
