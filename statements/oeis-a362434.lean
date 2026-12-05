import Mathlib

/-!
# OEIS A362434: numbers that are Fibonacci(i) + j^2 in exactly 4 ways

Source: https://oeis.org/A362434
Credit: Sudharsan Rajendiran

A362434 lists the numbers that can be written as `A000045(i) + j^2` with `i, j ≥ 0` in 4 ways
(`A000045(1)` and `A000045(2)` are counted separately, even though both are `1`). The entry conjectures
`a(n) = 1 + A000045(6n)^2/4`, and (Amiram Eldar, Dec 25 2025) that consequently
`Sum_{n≥1} 1/a(n) = sqrt(5)/4 - 1/2`. We state both as a conjunction.

Conventions: a way is a pair `(i, j)` of natural numbers with `fib i + j^2 = x`; since `fib i ≥ i - 1`,
every way has `i ≤ x + 1` and `j ≤ x`, so the ways are counted in `range (x+2) × range (x+1)`. In 4 ways
means exactly 4 ways. Offset 1: `a(n) = Nat.nth Has4Ways (n - 1)`; in the series we sum over
`n ≥ 0` the terms `1 / a(n + 1)`. `A000045(6n)` is even, so `/ 4` (natural division) is exact.
-/

namespace OMA.S_oeis_a362434

/-- The number of pairs `(i, j)` with `fib i + j^2 = x`. -/
def ways (x : ℕ) : ℕ :=
  ((Finset.range (x + 2) ×ˢ Finset.range (x + 1)).filter fun p => Nat.fib p.1 + p.2 ^ 2 = x).card

/-- `x` can be written as `fib i + j^2` in exactly 4 ways. -/
def Has4Ways (x : ℕ) : Prop := ways x = 4

/-- A362434(n), offset 1. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth Has4Ways (n - 1)

theorem main :
    (∀ n : ℕ, 1 ≤ n → a n = 1 + Nat.fib (6 * n) ^ 2 / 4) ∧
      HasSum (fun n : ℕ => 1 / (a (n + 1) : ℝ)) (Real.sqrt 5 / 4 - 1 / 2) := by
  sorry

end OMA.S_oeis_a362434
