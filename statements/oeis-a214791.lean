import Mathlib

/-!
# OEIS A214791: numbers n such that n + 8 = A214789(n)

Source: https://oeis.org/A214791
Credit: Sudharsan Rajendiran

A214789(n) is the smallest `k ≥ 2` such that `n` divides `F(k-1) + 8`, where `F = A000045` are the
Fibonacci numbers. A214791 lists the numbers `n ≥ 1` with `A214789(n) = n + 8`. The OEIS entry
states that it is only a conjecture that this sequence consists of primes except for 26. We state:
every `n ≥ 1` with `A214789(n) = n + 8`, other than `n = 26`, is prime.

Conventions: `Nat.fib` is the Fibonacci sequence with `fib 0 = 0`, `fib 1 = 1`; `n` is a term exactly when `n + 8` is the least
element of the set of such `k` (`IsLeast`).
-/

namespace OMA.S_oeis_a214791

/-- The set of `k ≥ 2` with `n ∣ F(k-1) + 8`. -/
def K (n : ℕ) : Set ℕ := {k : ℕ | 2 ≤ k ∧ n ∣ Nat.fib (k - 1) + 8}

/-- `n` is a term of A214791: `n ≥ 1` and the least element of `K n` is `n + 8`. -/
def IsTerm (n : ℕ) : Prop := 1 ≤ n ∧ IsLeast (K n) (n + 8)

theorem main : ∀ n : ℕ, IsTerm n → n ≠ 26 → n.Prime := by
  sorry

end OMA.S_oeis_a214791
