import Mathlib

/-!
# A265742: infinitely many k have an integer in [e*k - 1/k, e*k + 1/k]

Source: https://oeis.org/A265742
Credit: @ivillar

Status: open conjecture (Michel Lagneau, Dec 15 2015), as listed in the entry.

A265742 (offset 1, Michel Lagneau, Dec 15 2015): numbers k such that there exists at least an
integer in the interval [e*k - 1/k, e*k + 1/k] where e = 2.71828... is Euler's number; data 1, 2, 3,
4, 7, 14, 32, 39, 71, 142, 465, ...

Comment of the entry: Conjecture: the sequence is infinite.

Formalization notes:
* e is `Real.exp 1`; k ranges over the positive integers, and the interval is the closed real
  interval [e*k - 1/k, e*k + 1/k].
* `main` is the conjecture: the set of such k is infinite.
-/

namespace OMA.S_oeis_a265742

/-- The terms of A265742: positive integers k with an integer m in [e*k - 1/k, e*k + 1/k]. -/
def S : Set ℕ :=
  {k : ℕ | 1 ≤ k ∧ ∃ m : ℤ,
    Real.exp 1 * (k : ℝ) - 1 / (k : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ Real.exp 1 * (k : ℝ) + 1 / (k : ℝ)}

/-- Lagneau's conjecture: the sequence is infinite. -/
theorem main : S.Infinite := by
  sorry

end OMA.S_oeis_a265742
