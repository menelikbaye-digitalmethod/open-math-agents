import Mathlib

/-!
# A242963: Numbers n such that A242962(n) = sigma(n) = A000203(n).

Source: https://oeis.org/A242963
Credit: @xor2k

Lorenzo Sauras Altuzarra (Jan 27 2020), in the comment section of A242963:
  Conjecture: this sequence lists all the positive integers n such that, for some integer k,
  (sin(k*Pi/n))^2 is irrational.

Conventions:
* `sigma n` is A000203, the sum of the divisors of n.
* `tri n` is A000217, the triangular number n*(n+1)/2.
* `antisigma n` is A024816 by its own definition, the sum of the numbers less than n that do not
  divide n (the summand 0 is harmless).
* `b n` is A242962 by its own definition: b(1) = b(2) = 0 and, for n >= 3,
  b(n) = A000217(n) mod A024816(n), with `%` on ℕ (the modulus is positive for n >= 3).
* `S` is the set of terms of A242963 (offset 1, a list of positive integers): the n >= 1 with
  b(n) = sigma(n).
* The conjecture is stated as an equality of sets of natural numbers: S equals the set of the
  positive integers n for which some integer k makes sin(k*pi/n)^2 (a real number) irrational.
  This is the whole comment; nothing is left out.

Numerical check: a Python copy of the definitions gives b = 0, 0, 0, 1, 6, 3, 8, 15, 13, 18, 12,
28, 14, 24, 24, 31, 18, 39, 20, 42, ... (the DATA of A242962) and the elements of S below 3000
are 5 and all of 7..2999; the first terms 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
21, 22, 23, 24, 25 were compared with the DATA of A242963: identical for all 66 terms of the entry.
-/

namespace OMA.S_oeis_a242963

/-- A000203: the sum of the divisors of n. -/
def sigma (n : ℕ) : ℕ := ∑ d ∈ Nat.divisors n, d

/-- A000217: triangular numbers. -/
def tri (n : ℕ) : ℕ := n * (n + 1) / 2

/-- A024816: the sum of the numbers less than n that do not divide n. -/
def antisigma (n : ℕ) : ℕ := ∑ k ∈ (Finset.range n).filter (fun k => ¬ k ∣ n), k

/-- A242962: b(1) = b(2) = 0; for n >= 3, b(n) = A000217(n) mod A024816(n). -/
def b (n : ℕ) : ℕ := if n < 3 then 0 else tri n % antisigma n

/-- The terms of A242963: positive n with A242962(n) = sigma(n). -/
def S : Set ℕ := {n | 0 < n ∧ b n = sigma n}

/-- The terms of A242963 are exactly the positive integers n such that, for some integer k,
sin(k*pi/n)^2 is irrational. -/
theorem main :
    S = {n : ℕ | 0 < n ∧ ∃ k : ℤ, Irrational (Real.sin ((k : ℝ) * Real.pi / (n : ℝ)) ^ 2)} := by
  sorry

end OMA.S_oeis_a242963
