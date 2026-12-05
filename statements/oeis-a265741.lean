import Mathlib

/-!
# A265741: infinitely many integers lie in some interval [e*k - 1/k, e*k + 1/k]

Source: https://oeis.org/A265741
Credit: @ivillar

Status: open conjecture (Michel Lagneau, Dec 15 2015), as listed in the entry.

A265741 (offset 1, Michel Lagneau, Dec 15 2015): integers in the interval [e*k - 1/k, e*k + 1/k]
for some k > 0, where e = 2.71828... is Euler's number; data 2, 3, 5, 8, 11, 19, 38, 87, 106, 193,
386, ...

Comment of the entry: Conjecture: the sequence is infinite.

Formalization notes:
* e is `Real.exp 1`; the terms are the integers m in the closed real interval
  [e*k - 1/k, e*k + 1/k] for some integer k > 0.
* `main` is the conjecture: the set of such integers m is infinite.
-/

namespace OMA.S_oeis_a265741

/-- The terms of A265741: integers m in [e*k - 1/k, e*k + 1/k] for some k > 0. -/
def S : Set ℤ :=
  {m : ℤ | ∃ k : ℕ, 0 < k ∧
    Real.exp 1 * (k : ℝ) - 1 / (k : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ Real.exp 1 * (k : ℝ) + 1 / (k : ℝ)}

/-- Lagneau's conjecture: the sequence is infinite. -/
theorem main : S.Infinite := by
  sorry

end OMA.S_oeis_a265741
