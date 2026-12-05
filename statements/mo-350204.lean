import Mathlib

/-!
# Writing rational numbers as (a^k + b^k)/(c^k + d^k)

Source: https://mathoverflow.net/questions/350204
Credit: @jarrettbranch

The question: *Let k be an odd positive integer. Can every positive rational number n be written as
(a^k+b^k)/(c^k+d^k) where a,b,c,d are positive rational numbers/ rational numbers?* It notes the
answer is yes for `k = 1` and probably for `k = 3`, and asks about `k = 5, 7` and general `k`.

Conventions:
* The question offers two readings ("positive rational numbers/ rational numbers"). `main` uses the
  first, with `a, b, c, d` positive rationals (the denominator is then automatically nonzero).
* `main` states the affirmative answer for every odd positive `k`.
-/

namespace OMA.S_mo_350204

/-- The question of mo-350204, in the affirmative (positive rationals): for every odd `k ≥ 1`,
every positive rational is `(a^k + b^k)/(c^k + d^k)` with `a, b, c, d` positive rationals. -/
theorem main : ∀ k : ℕ, Odd k → ∀ q : ℚ, 0 < q →
    ∃ a b c d : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ q = (a ^ k + b ^ k) / (c ^ k + d ^ k) := by
  sorry

end OMA.S_mo_350204
