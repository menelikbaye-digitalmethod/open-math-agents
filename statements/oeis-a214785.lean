import Mathlib

/-!
# OEIS A214785: Numbers k such that k + 6 = A214783(k)

Source: https://oeis.org/A214785
Credit: Sudharsan Rajendiran

A214783(n) (offset 1) is the smallest `k` such that `n` divides `Fibonacci(k-1) + 3`.
A214785 lists the numbers `k` such that `k + 6 = A214783(k)` (data: 7, 13, 17, 53, 67, 97, ...).
The entry conjectures that all terms are prime.

Conventions: `k` in the definition of A214783 ranges over `k ≥ 1` (so `A214783(1) = 1`), and
`Fibonacci` is `Nat.fib` (`fib 0 = 0`, `fib 1 = 1`). Since A214783(n) need not exist for every
`n`, membership `A214783(n) = n + 6` is stated as `IsLeast {k | 1 ≤ k ∧ n ∣ fib (k - 1) + 3} (n + 6)`.
The conjecture: every `n ≥ 1` with this property is prime.
-/

namespace OMA.S_oeis_a214785

/-- The set of `k ≥ 1` such that `n` divides `Fibonacci(k-1) + 3`; A214783(n) is its least element. -/
def S (n : ℕ) : Set ℕ := {k : ℕ | 1 ≤ k ∧ n ∣ Nat.fib (k - 1) + 3}

/-- `n` is a term of A214785: `A214783(n) = n + 6`. -/
def IsTerm (n : ℕ) : Prop := 1 ≤ n ∧ IsLeast (S n) (n + 6)

theorem main : ∀ n : ℕ, IsTerm n → n.Prime := by
  sorry

end OMA.S_oeis_a214785
