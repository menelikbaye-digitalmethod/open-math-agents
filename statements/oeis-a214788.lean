import Mathlib

/-!
# OEIS A214788: numbers n such that n - 3 = A214787(n)

Source: https://oeis.org/A214788
Credit: Sudharsan Rajendiran

A214787(n) is the smallest `k ≥ 2` such that `n` divides `Fibonacci(k-1) + 5`, or zero if no such `k`
exists. A214788 lists the numbers `n ≥ 1` with `n - 3 = A214787(n)`. The entry conjectures that,
except for 8, all of these are primes.

Conventions: `Nat.fib` is the Fibonacci sequence with `fib 0 = 0`, `fib 1 = 1`; the equation
`n - 3 = A214787(n)` is read in `ℤ` (so no truncated subtraction is involved).
-/

namespace OMA.S_oeis_a214788

open Classical in
/-- A214787(n): the smallest `k ≥ 2` with `n ∣ Fibonacci(k-1) + 5`, or `0` if there is none. -/
noncomputable def b (n : ℕ) : ℕ :=
  if h : ∃ k, 2 ≤ k ∧ n ∣ Nat.fib (k - 1) + 5 then Nat.find h else 0

/-- Every `n ≥ 1` with `n - 3 = A214787(n)` is either `8` or a prime. -/
theorem main : ∀ n : ℕ, 1 ≤ n → (n : ℤ) - 3 = (b n : ℤ) → n = 8 ∨ n.Prime := by
  sorry

end OMA.S_oeis_a214788
