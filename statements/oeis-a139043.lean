import Mathlib

/-!
# A139043: Sum of the composite numbers at most 10^n

Source: https://oeis.org/A139043
Credit: @stoyanov-x

The source uses log for the natural logarithm and states that the displayed
approximation tends to a(n), meaning that their difference tends to zero.
-/

namespace OMA.S_oeis_a139043

noncomputable def sumCompositesUpTo (N : ℕ) : ℕ :=
  ∑ m ∈ Finset.Icc 1 N, if 1 < m ∧ ¬ m.Prime then m else 0

noncomputable def a (n : ℕ) : ℕ :=
  sumCompositesUpTo (10 ^ n)

noncomputable def approximation (n : ℕ) : ℝ :=
  (10 : ℝ) ^ n * ((10 : ℝ) ^ n + 1) / 2 - 1 -
    ((10 : ℝ) ^ n) ^ 2 / (2 * Real.log ((10 : ℝ) ^ n) - 1)

theorem main :
    Filter.Tendsto
      (fun n : ℕ => approximation n - (a n : ℝ))
      Filter.atTop (nhds 0) := by
  sorry

end OMA.S_oeis_a139043
