import Mathlib

/-!
# OEIS A361460: a(n) = 1 if A135504(n+1) = 2 * A135504(n), otherwise 0

Source: https://oeis.org/A361460
Credit: Sudharsan Rajendiran

Let `x = A135504`: `x(1) = 1` and `x(n) = x(n-1) + lcm(x(n-1), n)` for `n > 1`, and let
`A135506(n) = x(n+1)/x(n) - 1`. A361460(n) is 1 if `x(n+1) = 2 x(n)` and 0 otherwise. The OEIS entry
conjectures that `a(n) = 1` if and only if `A135506(n)` is not prime. We state: for every `n ≥ 1`,
`x(n+1) = 2 x(n)` if and only if `x(n+1)/x(n) - 1` is not prime.

Conventions: `y k = x(k+1)` is defined by `y 0 = 1`, `y (k+1) = y k + lcm (y k) (k+2)`, and
`x n = y (n - 1)` for `n ≥ 1`. The quotient `x(n+1)/x(n)` is exact since `x(n)` divides the lcm.
-/

namespace OMA.S_oeis_a361460

/-- `y k = A135504(k+1)`. -/
def y : ℕ → ℕ
  | 0 => 1
  | k + 1 => y k + Nat.lcm (y k) (k + 2)

/-- A135504(n) for `n ≥ 1`. -/
def x (n : ℕ) : ℕ := y (n - 1)

/-- A361460(n): 1 if `x(n+1) = 2 x(n)`, else 0. -/
def a (n : ℕ) : ℕ := if x (n + 1) = 2 * x n then 1 else 0

/-- A135506(n) = `x(n+1)/x(n) - 1`. -/
def b (n : ℕ) : ℕ := x (n + 1) / x n - 1

theorem main : ∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ ¬ (b n).Prime) := by
  sorry

end OMA.S_oeis_a361460
