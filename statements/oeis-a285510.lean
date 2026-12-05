import Mathlib

/-!
# A285510: Numbers k such that the average of the squarefree divisors of k is an integer.

Source: https://oeis.org/A285510
Credit: @xor2k

Formula section of A285510 (the sequence is by Ilya Gutkovskiy, Apr 20 2017; the first line is unsigned):
  a(n) ~ n (conjecture).
  Conjecture is true, since A072437 has density 0. - Robert Israel, Apr 24 2017

The statement formalized is the conjecture itself, a(n) ~ n. Israel's line is the reason he gives
(the complement of the sequence is 2*A072437, and A072437, the numbers with no prime factor of the
form 4k+3, has density 0); it is the proof idea and is not a part of the statement.

Conventions:
* A positive integer k is a term iff the number of squarefree divisors of k divides the sum of the
  squarefree divisors of k (the average is sum/number, and the number is at least 1 since 1 is a
  squarefree divisor). `S` is the set of terms; 0 is excluded explicitly.
* Offset 1: a(n) is `Nat.nth (· ∈ S) (n - 1)`, the (n-1)-th element of S counted from 0, so
  a(1) = 1, a(2) = 3, ...
* a(n) ~ n is stated as: a(n)/n tends to 1 as n tends to infinity (in ℝ).

Numerical check: a Python copy of the definition gives 1, 3, 5, 6, 7, 9, 11, 12, 13, 14, 15, 17,
18, 19, 21, 22, 23, 24, 25, 27, ... for the elements of S; compared with DATA: identical for all
82 terms of the entry. (The convergence is slow: a(100)/100 = 1.23, a(300)/300 = 1.19.)
-/

namespace OMA.S_oeis_a285510

open Filter Topology

/-- Numbers k ≥ 1 such that the average of the squarefree divisors of k is an integer. -/
def S : Set ℕ := {k | 0 < k ∧
  (k.divisors.filter Squarefree).card ∣ ∑ d ∈ k.divisors.filter Squarefree, d}

/-- A285510 (offset 1): the n-th element of S in increasing order. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (· ∈ S) (n - 1)

/-- a(n) ~ n. -/
theorem main : Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
  sorry

end OMA.S_oeis_a285510
