import Mathlib

/-!
# OEIS A265287: the `√2 x + 1` problem

Source: https://oeis.org/A265287
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

The `√2 x + 1` problem: start with a number `x`; if `x` is even, divide it by `2`, otherwise
multiply it by `√2` and add `1`, and then take the integer part. `a(n)` is the number of steps
needed to reach `1` (offset 1: `0, 1, 5, 2, 4, 6, 6, 3, 14, …`; e.g. `7 → 10 → 5 → 8 → 4 → 2 → 1`,
with `10 = ⌊7√2 + 1⌋`, so `a(7) = 6`). The entry states the conjecture: the trajectory reaches
`1` for all `n`.

Conventions:
* The map is `f(x) = x / 2` for even `x` and `f(x) = ⌊√2 · x + 1⌋` for odd `x`, the integer part
  being `Nat.floor` of the real number (which is nonnegative). `f^k` is the iterate `f^[k]`.
* All `n` means all `n ≥ 1` (offset 1).
-/

namespace OMA.S_oeis_a265287

/-- The map of the `√2 x + 1` problem. -/
noncomputable def f (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else ⌊Real.sqrt 2 * x + 1⌋₊

/-- The conjecture stated in the entry: every trajectory starting at `n ≥ 1` reaches `1`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, f^[k] n = 1 := by
  sorry

end OMA.S_oeis_a265287
