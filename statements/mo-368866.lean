import Mathlib

/-!
# The equation x^2 + y^3 = z! with y ≥ 0

Source: https://mathoverflow.net/questions/368866
Credit: @jarrettbranch

The asker found `6389296200^2 + 2173500^3 = 21!` as the largest solution of `x^2 + y^3 = z!` with
`y ≥ 0`, checked up to `33!`, and asks: *Are there other solutions to x^2 + y^3 = z! for z > 21?*
(see also OEIS A273553).

Conventions:
* `x` is an integer, and `x^2` depends only on `|x|`, so `x` ranges over `ℕ`; `y ≥ 0` is in `ℕ`.
* `main` states that there are none: every solution has `z ≤ 21`. (Heuristically the expected
  number of solutions with large `z` is summable.) A disproof would give a solution with `z > 21`.
-/

namespace OMA.S_mo_368866

/-- The question of mo-368866, in the negative: `x^2 + y^3 = z!` with `x, y ≥ 0` forces `z ≤ 21`. -/
theorem main : ∀ x y z : ℕ, x ^ 2 + y ^ 3 = z.factorial → z ≤ 21 := by
  sorry

end OMA.S_mo_368866
