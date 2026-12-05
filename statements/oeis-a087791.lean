import Mathlib

/-!
# OEIS A087791: indices n such that S^n(1) is an integer, S(x) = 3/2*ceiling(x)

Source: https://oeis.org/A087791
Credit: @max-otc

Claim: a(n) = 2n + O(sqrt(n)), where a lists, in increasing order, the indices n ≥ 0 with S^n(1) an integer.
Conventions: offset 0, so a(0) = 0; S acts on ℚ; a is Nat.nth of the index predicate (integer means denominator 1).
The statement uses Asymptotics.IsBigO as n tends to infinity.
-/

namespace OMA.S_oeis_a087791

/-- The map S(x) = 3/2 * ceiling(x) on rationals. -/
def S (x : ℚ) : ℚ := 3 / 2 * (⌈x⌉ : ℚ)

/-- Predicate: S^n(1) is an integer. -/
def P (n : ℕ) : Prop := (S^[n] 1).den = 1

/-- The sequence A087791: the n-th (from 0) index with S^n(1) an integer. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P n

theorem main : (fun n : ℕ => ((a n : ℝ) - 2 * (n : ℝ))) =O[Filter.atTop] (fun n : ℕ => Real.sqrt (n : ℝ)) := by
  sorry

end OMA.S_oeis_a087791
