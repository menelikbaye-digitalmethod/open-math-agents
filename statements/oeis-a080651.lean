import Mathlib

/-!
# OEIS A080651: numbers n such that n and Fibonacci(n) have the same number of divisors

Source: https://oeis.org/A080651
Credit: Sudharsan Rajendiran

A080651 (offset 1) lists the positive integers `n` with `d(n) = d(F(n))`, where `d` is the number
of divisors and `F` the Fibonacci numbers: `1, 3, 5, 6, 7, 8, 10, 11, 13, ...`. Chai Wah Wu
conjectured (Dec 30 2019) that `a(n) = A001605(n-8)` for `n ≥ 21`, where A001605 (offset 1) lists the
indices `m` such that `F(m)` is prime: `3, 4, 5, 7, 11, 13, ...`.

Conventions: `a n` is the `n`-th (1-indexed) element of `{m | 0 < m ∧ d(m) = d(F(m))}` and `b n` is
the `n`-th (1-indexed) element of `{m | F(m) is prime}`, both via `Nat.nth` (0-indexed, hence the
shift by one); `d(m)` is `(Nat.divisors m).card` and `F` is `Nat.fib`.
-/

namespace OMA.S_oeis_a080651

/-- A080651(n): the `n`-th positive integer `m` (1-indexed) such that `m` and `Fibonacci(m)` have
the same number of divisors. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth (fun m => 0 < m ∧ (Nat.divisors m).card = (Nat.divisors (Nat.fib m)).card) (n - 1)

/-- A001605(n): the `n`-th index `m` (1-indexed) such that `Fibonacci(m)` is prime. -/
noncomputable def b (n : ℕ) : ℕ :=
  Nat.nth (fun m => (Nat.fib m).Prime) (n - 1)

theorem main : ∀ n : ℕ, 21 ≤ n → a n = b (n - 8) := by
  sorry

end OMA.S_oeis_a080651
