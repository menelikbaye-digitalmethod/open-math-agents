import Mathlib

/-!
# A267861: `n = 2t + u^4 + v^4 + 2w^4 + 3x^4 + 4y^4 + 6z^4` with `t` equal to 0 or 1

Source: https://oeis.org/A267861
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A267861(n) (offset 1) is the number of ways to write `n` as
`2*t + u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4`, where `t` is 0 or 1, and `u, v, w, x, y, z`
are nonnegative integers with `u <= v` and `v > 0`: 1, 1, 2, 3, 3, 4, 5, 5, 5, 6, ...

Conjecture (Zhi-Wei Sun, first part): `a(n) > 0` for all `n`.

Formalization notes:
* The sequence has offset 1, and `n = 0` has no representation with `v > 0`, so the statement
  is for `n >= 1` (the comment's `n = 0, 1, 2, ...` cannot include 0).
* Only the positivity part is stated; the list of `n` with `a(n) = 1` and the claim about
  `n > 10^4` without the `2*t` term are not included.
-/

namespace OMA.S_oeis_a267861

/-- Every positive integer is `2t + u^4 + v^4 + 2w^4 + 3x^4 + 4y^4 + 6z^4` with `t ≤ 1`,
`u ≤ v` and `v > 0`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → ∃ t u v w x y z : ℕ,
      t ≤ 1 ∧ u ≤ v ∧ 0 < v ∧
        n = 2 * t + u ^ 4 + v ^ 4 + 2 * w ^ 4 + 3 * x ^ 4 + 4 * y ^ 4 + 6 * z ^ 4 := by
  sorry

end OMA.S_oeis_a267861
