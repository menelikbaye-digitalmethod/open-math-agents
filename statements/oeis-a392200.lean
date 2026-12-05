import Mathlib

/-!
# OEIS A392200: a(n) = gcd(A381466(n-1), n)

Source: https://oeis.org/A392200
Credit: Sudharsan Rajendiran

A392200(n) (offset 1) is `gcd(A381466(n-1), n)`, where A381466(0) = 4 and, for `n > 0`,
A381466(n) = A381466(n-1) + n if `g = 1`, otherwise `n / g`, with `g = gcd(A381466(n-1), n)`.
The entry conjectures that `a(n) < 1 + log(n)/log(1.2)`. At `n = 1` both sides equal `1`
(`a(1) = gcd(4, 1) = 1` and `log 1 = 0`), so the strict inequality is meant for `n ≥ 2`; we state
it for all `n ≥ 2` (checked numerically for `2 ≤ n < 2 * 10^6`).

Conventions: natural logarithm `Real.log`; `1.2` is written as `6/5`.
-/

namespace OMA.S_oeis_a392200

/-- A381466: `b(0) = 4`, `b(n) = b(n-1) + n` if `gcd(b(n-1), n) = 1`, else `n / gcd(b(n-1), n)`. -/
def b : ℕ → ℕ
  | 0 => 4
  | n + 1 => if Nat.gcd (b n) (n + 1) = 1 then b n + (n + 1) else (n + 1) / Nat.gcd (b n) (n + 1)

/-- A392200(n) = gcd(A381466(n-1), n). -/
def a (n : ℕ) : ℕ := Nat.gcd (b (n - 1)) n

theorem main : ∀ n : ℕ, 2 ≤ n → (a n : ℝ) < 1 + Real.log n / Real.log (6 / 5) := by
  sorry

end OMA.S_oeis_a392200
