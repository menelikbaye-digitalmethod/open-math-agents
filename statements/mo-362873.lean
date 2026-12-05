import Mathlib

/-!
# Integer solutions of `n = a³ + b³ + c³ - 3abc`

Source: https://mathoverflow.net/questions/362873

Question (MathOverflow 362873, 2020). Is anything known about how to find integer solutions of
`n = a³ + b³ + c³ - 3abc = (a + b + c)(a² + b² + c² - ab - ac - bc)`
for `n ≢ 3, 6 (mod 9)` and `a, b, c ∈ ℤ`?

`main` states the answer: an integer `n` is of the form `a³ + b³ + c³ - 3abc` with
`a, b, c ∈ ℤ` exactly when `n ≢ 3, 6 (mod 9)`. (The proof is constructive: `(k, k, k + 1)`,
`(k, k + 1, k + 1)` and `(k - 1, k, k + 1)` represent `3k + 1`, `3k + 2` and `9k`.)
-/

namespace OMA.S_mo_362873

/-- An integer is `a³ + b³ + c³ - 3abc` for some integers `a, b, c` iff it is not
congruent to `3` or `6` modulo `9`. -/
theorem main :
    ∀ n : ℤ, (∃ a b c : ℤ, n = a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c) ↔
      (n % 9 ≠ 3 ∧ n % 9 ≠ 6) := by
  sorry

end OMA.S_mo_362873
