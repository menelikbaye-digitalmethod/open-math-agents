import Mathlib

/-!
# OEIS A214792: Union of A214790 and A214791 (only nonprimes 10 and 26)

Source: https://oeis.org/A214792
Credit: Sudharsan Rajendiran

A214789(n) is the smallest `k ≥ 2` such that `n` divides `Fibonacci(k-1) + 8`. A214790 lists the
numbers `n` with A214789(n) = `n - 6`, A214791 those with A214789(n) = `n + 8`, and A214792 is their
union. The entry states that it is only a conjecture that `10` and `26` are the only nonprimes in
this sequence. We state: every `n ≥ 1` in the union that is not prime is `10` or `26`.

Conventions: `Nat.fib` is the Fibonacci sequence (`Nat.fib 0 = 0`, `Nat.fib 1 = 1`). The value
A214789(n) = `v` is stated as `IsLeast {k | 2 ≤ k ∧ n ∣ Nat.fib (k - 1) + 8} v`, which needs no
existence assumption; `n - 6` is truncated subtraction in `ℕ`, which is harmless because a least
element is at least `2`, forcing `n ≥ 8` in the first case.
-/

namespace OMA.S_oeis_a214792

/-- The set of `k ≥ 2` such that `n` divides `Fibonacci(k-1) + 8`; A214789(n) is its least element. -/
def K (n : ℕ) : Set ℕ := {k | 2 ≤ k ∧ n ∣ Nat.fib (k - 1) + 8}

/-- Membership in A214792 = A214790 ∪ A214791. -/
def InSeq (n : ℕ) : Prop := 1 ≤ n ∧ (IsLeast (K n) (n - 6) ∨ IsLeast (K n) (n + 8))

theorem main : ∀ n : ℕ, InSeq n → ¬ Nat.Prime n → n = 10 ∨ n = 26 := by
  sorry

end OMA.S_oeis_a214792
