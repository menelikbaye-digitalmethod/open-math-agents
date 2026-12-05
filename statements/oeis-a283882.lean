import Mathlib

/-!
# OEIS A283882: relative of the Hofstadter Q-sequence

Source: https://oeis.org/A283882
-- Credit: @max-otc

A283882 is defined by a(n) = max(0, n+67) for n <= 0 and
a(n) = a(n - a(n-1)) + a(n - a(n-2)) for n > 0, with offset 1 (the first
listed term is a(1) = 3).

The claim formalised here is the four-part description of the terms given in
the Formula section. Here "index" means the index of the term, and `n` is an
integer parameter.

* If the index is between 35 and 72 (inclusive), then
  a(5n) = 138n-759, a(5n+1) = 5, a(5n+2) = 138, a(5n+3) = 3, a(5n+4) = 5.
* If the index is between 78 and 1245 (inclusive), then
  a(5n) = 1311, a(5n+1) = 3, a(5n+2) = 5, a(5n+3) = 1311n-17181, a(5n+4) = 5.
* If the index is between 1251 and 309192 (inclusive), then
  a(5n) = 5, a(5n+1) = 19047817435n-1178393232110703, a(5n+2) = 5,
  a(5n+3) = 19047817435, a(5n+4) = 3.
* If the index is between 309336 and 19047817368 (inclusive), then
  a(5n) = 5, a(5n+1) = 309258n-76697295, a(5n+2) = 5, a(5n+3) = 309258,
  a(5n+4) = 3.

Conventions: `aux f m` evaluates the recursion on integer arguments with a fuel
parameter `f`. Since `a(n-1) >= 1` for `n >= 1`, each recursive call goes to a
strictly smaller index, so the fuel `f = n` for the top-level call
`a n = aux n n` is always sufficient. Values are integers (`ℤ`).
-/

namespace OMA.S_oeis_a283882

/-- Fuel-based evaluation of the recursion:
`m ≤ 0 ↦ max 0 (m+67)`, `m > 0 ↦ a(m - a(m-1)) + a(m - a(m-2))`. -/
def aux : ℕ → ℤ → ℤ
  | 0, m => max 0 (m + 67)
  | f + 1, m =>
      if m ≤ 0 then max 0 (m + 67)
      else aux f (m - aux f (m - 1)) + aux f (m - aux f (m - 2))

/-- A283882(n) for `n ≥ 1` (fuel `n` suffices). -/
def a (n : ℕ) : ℤ := aux n (n : ℤ)

theorem main :
    (∀ n : ℕ,
      (35 ≤ 5 * n → 5 * n ≤ 72 → a (5 * n) = 138 * (n : ℤ) - 759) ∧
      (35 ≤ 5 * n + 1 → 5 * n + 1 ≤ 72 → a (5 * n + 1) = 5) ∧
      (35 ≤ 5 * n + 2 → 5 * n + 2 ≤ 72 → a (5 * n + 2) = 138) ∧
      (35 ≤ 5 * n + 3 → 5 * n + 3 ≤ 72 → a (5 * n + 3) = 3) ∧
      (35 ≤ 5 * n + 4 → 5 * n + 4 ≤ 72 → a (5 * n + 4) = 5)) ∧
    (∀ n : ℕ,
      (78 ≤ 5 * n → 5 * n ≤ 1245 → a (5 * n) = 1311) ∧
      (78 ≤ 5 * n + 1 → 5 * n + 1 ≤ 1245 → a (5 * n + 1) = 3) ∧
      (78 ≤ 5 * n + 2 → 5 * n + 2 ≤ 1245 → a (5 * n + 2) = 5) ∧
      (78 ≤ 5 * n + 3 → 5 * n + 3 ≤ 1245 → a (5 * n + 3) = 1311 * (n : ℤ) - 17181) ∧
      (78 ≤ 5 * n + 4 → 5 * n + 4 ≤ 1245 → a (5 * n + 4) = 5)) ∧
    (∀ n : ℕ,
      (1251 ≤ 5 * n → 5 * n ≤ 309192 → a (5 * n) = 5) ∧
      (1251 ≤ 5 * n + 1 → 5 * n + 1 ≤ 309192 →
        a (5 * n + 1) = 19047817435 * (n : ℤ) - 1178393232110703) ∧
      (1251 ≤ 5 * n + 2 → 5 * n + 2 ≤ 309192 → a (5 * n + 2) = 5) ∧
      (1251 ≤ 5 * n + 3 → 5 * n + 3 ≤ 309192 → a (5 * n + 3) = 19047817435) ∧
      (1251 ≤ 5 * n + 4 → 5 * n + 4 ≤ 309192 → a (5 * n + 4) = 3)) ∧
    (∀ n : ℕ,
      (309336 ≤ 5 * n → 5 * n ≤ 19047817368 → a (5 * n) = 5) ∧
      (309336 ≤ 5 * n + 1 → 5 * n + 1 ≤ 19047817368 →
        a (5 * n + 1) = 309258 * (n : ℤ) - 76697295) ∧
      (309336 ≤ 5 * n + 2 → 5 * n + 2 ≤ 19047817368 → a (5 * n + 2) = 5) ∧
      (309336 ≤ 5 * n + 3 → 5 * n + 3 ≤ 19047817368 → a (5 * n + 3) = 309258) ∧
      (309336 ≤ 5 * n + 4 → 5 * n + 4 ≤ 19047817368 → a (5 * n + 4) = 3)) := by
  sorry

end OMA.S_oeis_a283882
