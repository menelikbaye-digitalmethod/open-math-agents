import Mathlib

/-!
# OEIS A214784: numbers n such that n-4 = A214783(n)

Source: https://oeis.org/A214784

Credit: @max-otc

Claim (the comment's conjecture): every term of A214784 is prime. That is, if n-4 is the smallest k with n dividing Fibonacci(k-1)+3, then n is prime.
Conventions: A214783(n) is the smallest k ≥ 1 with n ∣ Fib(k-1)+3, expressed with IsLeast, so no placeholder value is used when no such k exists. Here n ≥ 1, and for n < 4 truncated subtraction gives 0, which is not a valid k.
Not stated here: the comment's wording is ambiguous; the converse, that primes appear, is not claimed.
-/

namespace OMA.S_oeis_a214784

/-- k is the value A214783(n): the least k ≥ 1 with n ∣ Fib(k-1)+3. -/
def IsA214783 (n k : ℕ) : Prop :=
  IsLeast {j : ℕ | 1 ≤ j ∧ n ∣ Nat.fib (j - 1) + 3} k

theorem main : ∀ n : ℕ, 1 ≤ n → IsA214783 n (n - 4) → n.Prime := by
  sorry

end OMA.S_oeis_a214784
