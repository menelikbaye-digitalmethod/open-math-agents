import Mathlib

/-!
# OEIS A245046: Smallest non-Fibonacci k with k^2 + F(n)^2 a product of two distinct Fibonacci numbers

Source: https://oeis.org/A245046
Credit: Sudharsan Rajendiran

A245046(n) (offset 1) is the smallest non-Fibonacci number `k` such that `k^2 + F(n)^2 = f1*f2`,
where `F(n)` is the `n`-th Fibonacci number and `f1`, `f2` are distinct Fibonacci numbers.
Data: `70, 70, 6, 991, 27, 183, 443, 38, 27, 373`. Michel Lagneau (Jul 2014) conjectures:
if such `k` exists, the number of solutions in non-Fibonacci `k` of `k^2 + F(n)^2 = f1*f2` is
finite. Since the empty set is finite, we state it as: for every `n ≥ 1`, the set of such `k` is
finite. (The separate remark that the sequence is probably finite is not precise and is not stated.)

Conventions: Fibonacci numbers are `Nat.fib m` (`F(0) = 0`, `F(1) = F(2) = 1`); `k` is a natural
number that is not of the form `Nat.fib m`; `f1 = Nat.fib i` and `f2 = Nat.fib j` are required to
be distinct as numbers (as in the entry, where `f1 = f2` is excluded, e.g. `4^2 + 3^2 = 5*5`).
-/

namespace OMA.S_oeis_a245046

/-- The non-Fibonacci solutions `k` of `k^2 + F(n)^2 = f1*f2` with `f1 ≠ f2` Fibonacci numbers. -/
def solutions (n : ℕ) : Set ℕ :=
  {k | (¬ ∃ m, Nat.fib m = k) ∧
    ∃ i j : ℕ, Nat.fib i ≠ Nat.fib j ∧ k ^ 2 + Nat.fib n ^ 2 = Nat.fib i * Nat.fib j}

theorem main : ∀ n : ℕ, 1 ≤ n → (solutions n).Finite := by
  sorry

end OMA.S_oeis_a245046
