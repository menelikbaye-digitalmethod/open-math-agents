import Mathlib

/-!
# The Diophantine equation n^2 = c(4ab - a - b) - b

Source: https://mathoverflow.net/questions/336352
Credit: @jarrettbranch

The question: *Let n be a positive integer. The Diophantine equation n^2 = c(4ab-a-b)-b,
(a,b,c ∈ ℤ^+) is solvable for n ≡ ±1 (mod 3), but I stuck for n ≡ 0 (mod 3). Is there any method
to solve it?* (For `n = 3k ± 1` the asker gives the solution `b = c = 1`, `a = 3k^2 ± 2k + 1`.)

Conventions:
* The open case is `n ≡ 0 (mod 3)`. The question is whether the equation is solvable there too, in
  positive integers `a, b, c`. The equation is stated in `ℤ`.
* `main` states solvability for every positive `n` divisible by 3. A disproof would give a
  multiple of 3 for which there is no solution.
-/

namespace OMA.S_mo_336352

/-- The question of mo-336352, in the affirmative for the open case: for every positive multiple
`n` of 3 the equation `n^2 = c(4ab - a - b) - b` has a solution in positive integers. -/
theorem main : ∀ n : ℕ, 0 < n → 3 ∣ n → ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧
    (n : ℤ) ^ 2 = c * (4 * a * b - a - b) - b := by
  sorry

end OMA.S_mo_336352
