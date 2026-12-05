import Mathlib

/-!
# Asymptotics of harmonic knapsack problem

Source: https://mathoverflow.net/questions/511838
Credit: @zarnab222-dev

The source adds the numbers 1/2, 1/3, ..., 1/n, each any number of times (or not at all), to get a
sum smaller than 1 but as close as possible to 1, and states: For n = 12, the optimal solution is
1/5 + 1/5 + 1/8 + 1/9 + 1/11 + 1/11 + 1/11 + 1/11 = 3959/3960, with a gap from 1 of just 1/3960.
This worked example is stated here: a choice is a multiplicity function c (c i copies of 1/i for
2 <= i <= 12), the displayed choice has sum 3959/3960, and every choice with sum < 1 has sum at
most 3959/3960. Sums are computed in the rationals.
-/

namespace OMA.S_mo_511838

/-- The sum of c i copies of 1 / i over 2 <= i <= n. -/
def sumOf (c : ℕ → ℕ) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.Icc 2 n, (c i : ℚ) / i

/-- The displayed solution: two copies of 1/5, one of 1/8, one of 1/9, four of 1/11. -/
def best : ℕ → ℕ := fun i =>
  if i = 5 then 2 else if i = 8 then 1 else if i = 9 then 1 else if i = 11 then 4 else 0

theorem main : sumOf best 12 = 3959 / 3960 ∧
    ∀ c : ℕ → ℕ, sumOf c 12 < 1 → sumOf c 12 ≤ 3959 / 3960 := by
  sorry

end OMA.S_mo_511838
