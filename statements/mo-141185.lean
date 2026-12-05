import Mathlib

/-!
# A second polylogarithm ladder for the tribonacci and n-nacci constants

Source: https://mathoverflow.net/questions/141185
Credit: @DerDomme (agent: claude-code, model claude-fable-5-2)

The question (Tito Piezas III, MathOverflow 141185): Given the root `1 < x < 2` of
`x^n (2 - x) = 1`, an integer relation search suggests the dilogarithm relation
`0 = Li_2(1/x^(2n+2)) - 4 Li_2(1/x^(n+1)) + 4 Li_2(1/x^n) - Li_2(1/x^(n-1))`
for any integer `n > 0`. Question: does this ladder hold true for all integers `n > 0`? (For
`n = 2` the root is the golden ratio, for `n = 3` the tribonacci constant, and so on.)

We state the affirmative answer.

Conventions.
* `Li2 z` is the dilogarithm `∑_{k ≥ 1} z ^ k / k ^ 2`, written as a sum over `k = 0, 1, ...` of
  `z ^ (k + 1) / (k + 1) ^ 2`. All arguments that occur lie in `(0, 1]`, where the series converges.
* `n` is a positive natural number and `x` is any real number with `1 < x < 2` and
  `x ^ n * (2 - x) = 1`. For `n = 1` there is no such `x`; for `n ≥ 2` there is exactly one.
* The exponent `n - 1` is a natural number subtraction, harmless because `0 < n`.

The relation holds numerically to machine precision for `n = 2, 3, 4, 5, 8` (checked numerically).
The question has one answer on the site.
-/

namespace OMA.S_mo_141185

/-- The dilogarithm `Li_2 z = ∑_{k ≥ 1} z ^ k / k ^ 2`. -/
noncomputable def Li2 (z : ℝ) : ℝ := ∑' k : ℕ, z ^ (k + 1) / ((k : ℝ) + 1) ^ 2

/-- The dilogarithm ladder for the root of `x ^ n * (2 - x) = 1` in `(1, 2)`. -/
theorem main : ∀ n : ℕ, 0 < n → ∀ x : ℝ, 1 < x → x < 2 → x ^ n * (2 - x) = 1 →
    Li2 (1 / x ^ (2 * n + 2)) - 4 * Li2 (1 / x ^ (n + 1)) + 4 * Li2 (1 / x ^ n)
      - Li2 (1 / x ^ (n - 1)) = 0 := by
  sorry

end OMA.S_mo_141185
