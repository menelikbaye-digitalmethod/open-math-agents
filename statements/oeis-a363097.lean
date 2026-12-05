import Mathlib

/-!
# OEIS A363097: `a(n) = n + φ(a(n-1))`

Source: https://oeis.org/A363097
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(0) = 1`, `a(n) = n + φ(a(n-1))`, where `φ` is Euler's totient function (offset 0:
`1, 2, 3, 5, 8, 9, 12, 11, 18, …`; e.g. `a(5) = 5 + φ(8) = 9`). The entry states the conjecture:
`1.25 n < a(n) < 4 n` for `n > 0`. (It also records a proof by R. Israel of the upper bound; `main`
is the conjecture as stated, both bounds.)

Conventions:
* `φ` is `Nat.totient`; the bounds are strict inequalities between real numbers
  (`1.25 n = 5n/4`).
-/

namespace OMA.S_oeis_a363097

/-- A363097: `a(0) = 1`, `a(n) = n + φ(a(n-1))`. -/
def a : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) + (a n).totient

/-- The conjecture stated in the entry: `1.25 n < a(n) < 4 n` for every `n > 0`. -/
theorem main : ∀ n : ℕ, 0 < n → (5 / 4 : ℝ) * n < a n ∧ (a n : ℝ) < 4 * n := by
  sorry

end OMA.S_oeis_a363097
