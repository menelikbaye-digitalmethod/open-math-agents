import Mathlib

/-!
# Gaps between values of x^2 + s y^2 at integer points

Source: https://mathoverflow.net/questions/377453
Credit: @jarrettbranch

The question: *Suppose that s is a positive irrational number. Consider all possible values of the
sum x^2+sy^2 where x and y are integers. These values form a set W = {0 = w_1 < w_2 < ...}. Can the
gaps w_{k+1} - w_k, k = 1,2,..., always remain smaller than a constant C(s)?*

Conventions:
* `W s` is the set of values `x^2 + s y^2` for `x, y ∈ ℤ`. Its elements listed increasingly are
  the `w_k`. All gaps are bounded by `C` exactly when every `w ∈ W` has a larger element of `W`
  within distance `C` (the next element `w_{k+1}` is then at most `w + C`).
* `main` states the affirmative answer: for every positive irrational `s`, the gaps are bounded by
  some constant `C(s)`.
-/

namespace OMA.S_mo_377453

/-- The values `x^2 + s y^2` at integer points. -/
def W (s : ℝ) : Set ℝ := {w | ∃ x y : ℤ, w = (x : ℝ) ^ 2 + s * (y : ℝ) ^ 2}

/-- The question of mo-377453, in the affirmative: for every positive irrational `s`, the gaps
between consecutive values of `x^2 + s y^2` are bounded. -/
theorem main : ∀ s : ℝ, 0 < s → Irrational s →
    ∃ C : ℝ, ∀ w ∈ W s, ∃ w' ∈ W s, w < w' ∧ w' ≤ w + C := by
  sorry

end OMA.S_mo_377453
