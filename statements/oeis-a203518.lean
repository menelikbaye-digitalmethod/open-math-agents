import Mathlib

/-!
# A203518: a(n) = Product_{2 <= i < j <= n+1} (F(i) + F(j)), where F = A000045 (Fibonacci numbers)

Source: https://oeis.org/A203518
Credit: @marcusbuffett

Comment of A203518 (the entry is by Clark Kimberling, Jan 03 2012):
  Each term divides its successor, as in A203519. It is conjectured that each term is divisible by
  the corresponding superfactorial, A000178(n). See A093883 for a guide to related sequences.
A203518 has offset 1 (data 1, 3, 60, 20160, 259459200, ...), and the conjecture is stated as
printed: A000178(n) divides A203518(n) for every n >= 1. A000178(n) = Product_{k=0..n} k!
(1, 1, 2, 12, 288, ...), offset 0. F(i) is Mathlib's `Nat.fib i` (F(0) = 0, F(1) = F(2) = 1).
This is the reading used for the same comment in the companion entry
https://oeis.org/A203521 (the same product over primes).
-/

namespace OMA.S_oeis_a203518

/-- A203518(n) = Product_{2 <= i < j <= n+1} (F(i) + F(j)). -/
def a (n : ℕ) : ℕ :=
  ∏ j ∈ Finset.Ico 2 (n + 2), ∏ i ∈ Finset.Ico 2 j, (Nat.fib i + Nat.fib j)

/-- A000178(n) = Product_{k=0..n} k!, the superfactorial. -/
def sf (n : ℕ) : ℕ := ∏ k ∈ Finset.range (n + 1), k.factorial

/-- The comment's conjecture: A000178(n) divides A203518(n) for every n >= 1. -/
theorem main : ∀ n : ℕ, 1 ≤ n → sf n ∣ a n := by
  sorry

end OMA.S_oeis_a203518
