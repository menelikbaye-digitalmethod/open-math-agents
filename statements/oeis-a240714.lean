import Mathlib

/-!
# A240714: Goldbach decompositions avoiding differences 6 and 12

Source: https://oeis.org/A240714
Credit: @jarrettbranch

A240714 lists the even numbers whose unordered two-primes decomposition set does not contain two
groups `n = p1+p2 = p3+p4` such that `|p1-p3| = 6` or `12`: `2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 32,
68, 152, 458` (with `p1 = p2` or `p3 = p4` allowed). The entry records: *Conjecture: this sequence
is finite and all elements are listed.*

Conventions:
* A decomposition of the even number `n` is an unordered pair `{p, n - p}` of primes, recorded by
  its smaller prime `p ≤ n/2`. As in the entry's example (for `152`, the decompositions
  `3+149, 13+139, 43+109, 73+79` give smaller primes `3, 13, 43, 73`), `p1` and `p3` are the
  smaller primes of two decompositions. Since `p1 + p2 = p3 + p4`, the larger primes then differ by
  the same amount.
* The terms are the positive even `n` with no two such smaller primes at distance `6` or `12`.
  (This reproduces the listed data, e.g. it excludes `22 = 5+17 = 11+11`.) `main` states that the
  14 listed numbers are all the terms.
-/

namespace OMA.S_oeis_a240714

/-- `p` is the smaller prime of a decomposition of `n` into two primes. -/
def IsSmallerPart (n p : ℕ) : Prop := p.Prime ∧ (n - p).Prime ∧ 2 * p ≤ n

/-- The terms of A240714. -/
def terms : Set ℕ :=
  {n | 0 < n ∧ Even n ∧ ¬ ∃ p q : ℕ, IsSmallerPart n p ∧ IsSmallerPart n q ∧ (q = p + 6 ∨ q = p + 12)}

/-- OEIS A240714 conjecture: the sequence is finite and all its elements are listed. -/
theorem main : terms = {2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 32, 68, 152, 458} := by
  sorry

end OMA.S_oeis_a240714
