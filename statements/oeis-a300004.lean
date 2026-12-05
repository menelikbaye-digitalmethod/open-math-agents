import Mathlib

/-!
# OEIS A300004: first differences of the numbers avoiding all Fibonacci congruences

Source: https://oeis.org/A300004
Credit: Sudharsan Rajendiran

A292794 lists, in increasing order, the nonnegative integers `m` such that `m` is not congruent to
`F(k)` modulo `F(k+1)` for any `k > 1`, where `F` are the Fibonacci numbers (it begins
`0, 4, 6, 10, 12, 16, ...`). A300004(n) = A292794(n+1) - A292794(n), with offset 0. The entry states
that it has been conjectured that every even number occurs in A300004.

Conventions: Fibonacci numbers are `Nat.fib` (`F(0) = 0`, `F(1) = 1`). A292794 is
`Nat.nth` of the set `S`, indexed from 0. Since A292794 is strictly increasing, every term of A300004
is positive, so every even number is read as every positive even number.
-/

namespace OMA.S_oeis_a300004

/-- The set of A292794: `m` is not congruent to `F(k)` modulo `F(k+1)` for any `k > 1`. -/
def S : Set ℕ := {m | ∀ k, 2 ≤ k → ¬ m ≡ Nat.fib k [MOD Nat.fib (k + 1)]}

/-- A292794(n), the `n`-th element (from 0) of `S`. -/
noncomputable def b (n : ℕ) : ℕ := Nat.nth (· ∈ S) n

/-- A300004(n) = A292794(n+1) - A292794(n). -/
noncomputable def a (n : ℕ) : ℕ := b (n + 1) - b n

theorem main : ∀ m : ℕ, 0 < m → Even m → ∃ n, a n = m := by
  sorry

end OMA.S_oeis_a300004
