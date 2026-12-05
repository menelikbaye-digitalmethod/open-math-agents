import Mathlib

/-!
# A228429: `n = x + y` with `p(39, x) + p(40, y)` prime (polygonal numbers)

Source: https://oeis.org/A228429
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A228429(n) (offset 1) is the number of ways to write `n = x + y` (`x, y > 0`) with
`p(39, x) + p(40, y)` prime, where `p(m, k)` denotes the `m`-gonal number
`(m-2)*k*(k-1)/2 + k`: 0, 1, 1, 1, 2, 1, 1, 2, 1, 1, 3, 1, 3, ...

Conjecture (OEIS comment, from a conjecture of Zhi-Wei Sun in A228425): `a(n) > 0` for all
`n > 1`.

Formalization notes:
* `(m-2)*k*(k-1)` is even, so the natural-number division by 2 is exact.
* The general conjecture of the entry (for each `m >= 3`, every sufficiently large `n`) has an
  unspecified threshold and is not stated here.
-/

namespace OMA.S_oeis_a228429

/-- The `m`-gonal number `p(m, k) = (m-2) k (k-1)/2 + k`. -/
def p (m k : ℕ) : ℕ :=
  (m - 2) * k * (k - 1) / 2 + k

/-- Every `n > 1` is `x + y` with `x, y > 0` and `p(39, x) + p(40, y)` prime. -/
theorem main :
    ∀ n : ℕ, 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (p 39 x + p 40 y).Prime := by
  sorry

end OMA.S_oeis_a228429
