import Mathlib

/-!
# OEIS A300000: eventually every term contains all ten digits

Source: https://oeis.org/A300000
The sum of the first `n` terms of the sequence is the concatenation of the first `n` digits of
the sequence, with `a(1) = 1`; the sequence is always extended with the smallest integer not yet
present and not leading to a contradiction. Offset 1, terms 1, 10, 99, 999, 9990, 99900, ...
As the entry explains (M. F. Hasler, Feb 22 2018), `Sum_{k=1..n} a(k) = c(n)`, the concatenation
of the first `n` digits, so `a(n) = c(n) - c(n-1)`, and for `n > 2` this defines `a(n)`
recursively.
Conjecture (Michael S. Branicky, Dec 07 2020): `a(n)` contains all ten digits for `n ≥ 4280`.
(The entry adds that it holds through `a(169000)`.)

Conventions. The sequence is built by the entry's recursion: `a(1) = 1`, `a(2) = 10` (the
smallest choice: `1 + a(2)` must be `1` followed by the first digit of `a(2)`), and for `n ≥ 3`,
`c(n) = 10 c(n-1) + D(n)` where `c(n-1) = a(1) + ... + a(n-1)` and `D(n)` is the `n`-th digit of
the decimal concatenation `a(1) a(2) ...`, which is already among the digits of
`a(1), ..., a(n-1)`; so `a(n) = 9 c(n-1) + D(n)`. Digits are decimal, most significant first.
`terms n = [a(1), ..., a(n)]`. "`a(n)` contains all ten digits" means every `d ∈ {0, ..., 9}`
occurs among the decimal digits of `a(n)`. This definition reproduces the 23 listed terms, and
the digit 4 first occurs in `a(4280)`, as the entry says.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a300000

/-- The decimal digits of `m`, most significant first. -/
def decDigits (m : ℕ) : List ℕ :=
  (Nat.digits 10 m).reverse

/-- `terms n = [a(1), ..., a(n)]`. -/
def terms : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | 2 => [1, 10]
  | n + 3 =>
    let l := terms (n + 2)
    l ++ [9 * l.sum + (l.flatMap decDigits).getD (n + 2) 0]

/-- A300000, offset 1. -/
def a (n : ℕ) : ℕ :=
  (terms n).getD (n - 1) 0

theorem main : ∀ n : ℕ, 4280 ≤ n → ∀ d : ℕ, d < 10 → d ∈ Nat.digits 10 (a n) := by
  sorry

end OMA.S_oeis_a300000
