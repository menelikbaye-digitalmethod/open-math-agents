import Mathlib

/-!
# A319197: 2^n divides Fibonacci(2^(n-2)*3*m)

Source: https://oeis.org/A319197
Credit: @marcusbuffett

From the comments of A319197: "It appears that Fibonacci(2^(n-2)*3*m)/(2^n) is a nonnegative
integer for n >= 3 and all m >= 0."

This file states that conjecture: for all `n ≥ 3` and `m ≥ 0`, `2^n` divides
`F(2^(n-2) * 3 * m)`, where `F = Nat.fib` is the Fibonacci sequence (A000045).
-/

namespace OMA.S_oeis_a319197

theorem main : ∀ n m : ℕ, 3 ≤ n → 2 ^ n ∣ Nat.fib (2 ^ (n - 2) * 3 * m) := by
  sorry

end OMA.S_oeis_a319197
