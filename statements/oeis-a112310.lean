import Mathlib

/-!
# A112310: Number of terms in lazy Fibonacci representation of n.

Source: https://oeis.org/A112310
Credit: @xor2k

Gary W. Adamson (Nov 02 2010), in the comment section of A112310:
  Conjecture: if we split the sequence in groups that contain Fibonacci(k) terms like (0), (1),
  (1, 2), (2, 2, 3), (2, 3, 3, 3, 4), (3, 3, 4, 3, 4, 4, 4, 5) etc, the sums in the groups are the
  terms of A023610.

Conventions:
* Lazy Fibonacci representation (A112309, A104326; offset 0): n is written as a sum of distinct
  Fibonacci numbers F_i with i ≥ 2 (F_2 = 1, F_3 = 2, F_4 = 3, ...) such that no two consecutive
  Fibonacci numbers below the largest one used are both missing (the binary digit vector does not
  contain 00, in the words of A104326). The empty sum represents 0. A representation is given by
  its set s of indices i.
* `lazyReps n` is the finite set of all lazy representations of n. Only indices i with F_i ≤ n can
  occur (`idx n`, an initial segment of 2, 3, 4, ...), and two consecutive missing indices above
  `idx n` are above every index used, so searching inside `idx n` loses nothing; this keeps the
  definition computable. The lazy representation exists and is unique (classical; it is proved as
  part of the proof), so `lazyReps n` has exactly one element and `a n`, the sum of the numbers of
  terms over `lazyReps n`, is the number of terms of the lazy representation of n.
* A023610 (offset 0) is defined by its name, Convolution of Fibonacci numbers and {F(2), F(3),
  F(4), ...}, the Fibonacci numbers starting at F(1) (F(0) = 0 contributes nothing):
  A023610(n) = sum over i + j = n of F(i+1) * F(j+2) = 1, 3, 7, 15, 30, 58, ...
* Grouping, as in the examples of the comment: the groups have 1, 1, 2, 3, 5, 8, ... terms, i.e.
  group k (k ≥ 1) has Fibonacci(k) terms and consists of a(F(k+1) - 1), ..., a(F(k+2) - 2); the
  groups tile the sequence from a(0) on. The group sums are 0, 1, 3, 7, 15, 30, ...
* Index alignment and range: the sum of group k is A023610(k - 2) for every k ≥ 2. The first group
  (0) has sum 0, which is not a term of A023610 (offset 0, all terms positive; 0 would be the term
  of index -1 of the recurrence), so the sentence as written fails for the first group under every
  alignment; this edge slip is corrected by stating the claim for all groups from the second on.

Numerical check: a Python copy of the definitions gives a(0..24) = 0, 1, 1, 2, 2, 2, 3, 2, 3, 3,
3, 4, 3, 3, 4, 3, 4, 4, 4, 5, 3, 4, 4, 4, 5; compared with DATA of A112310: identical for all 105
terms (uniqueness of the representation checked for n ≤ 400). The convolution reproduces all 36
DATA terms of A023610, and the group sums for k = 2..12 are 1, 3, 7, 15, 30, 58, 109, 201, 365,
655, 1164.
-/

namespace OMA.S_oeis_a112310

/-- The indices i ≥ 2 with F_i ≤ n: the only Fibonacci numbers that can occur in a sum equal
to n. -/
def idx (n : ℕ) : Finset ℕ := (Finset.Icc 2 (n + 1)).filter (fun i => Nat.fib i ≤ n)

/-- The lazy Fibonacci representations of n, as sets of indices: the Fibonacci numbers F_i, i in s,
sum to n, and whenever F_i and F_(i+1) are both missing, every Fibonacci number used is below
F_i. -/
def lazyReps (n : ℕ) : Finset (Finset ℕ) :=
  (idx n).powerset.filter (fun s =>
    ∑ i ∈ s, Nat.fib i = n ∧ ∀ i ∈ idx n, i ∉ s → i + 1 ∉ s → ∀ j ∈ s, j < i)

/-- A112310 (offset 0): the number of terms in the lazy Fibonacci representation of n. -/
def a (n : ℕ) : ℕ := ∑ s ∈ lazyReps n, s.card

/-- A023610 (offset 0): convolution of the Fibonacci numbers F(1), F(2), ... and
F(2), F(3), .... -/
def A023610 (n : ℕ) : ℕ := ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, Nat.fib (p.1 + 1) * Nat.fib (p.2 + 2)

/-- Adamson's conjecture: for k ≥ 2 the group of the Fibonacci(k) terms
a(F(k+1) - 1), ..., a(F(k+2) - 2) has sum A023610(k - 2). -/
theorem main : ∀ k : ℕ, 2 ≤ k →
    ∑ i ∈ Finset.range (Nat.fib k), a (Nat.fib (k + 1) - 1 + i) = A023610 (k - 2) := by
  sorry

end OMA.S_oeis_a112310
