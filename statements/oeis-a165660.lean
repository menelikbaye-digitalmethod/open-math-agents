import Mathlib

/-!
# OEIS A165660: denominators of A007504(n)/A033955(n+1)

Source: https://oeis.org/A165660
Credit: Sudharsan Rajendiran

A165660(n) (offset 1) is the denominator of `A007504(n)/A033955(n+1)`, where `A007504(n)` is the
sum of the first `n` primes and `A033955(m) = Sum_{k=1..m-1} (prime(m) mod prime(k))`; A165659(n) is
the corresponding numerator. The entry conjectures: with the exception of the second term,
`2 ≤ A165659(n)/A165660(n) < 3`. Since `A165659(n)/A165660(n) = A007504(n)/A033955(n+1)`, we state
this as `2 ≤ A007504(n)/A033955(n+1) < 3` for all `n ≥ 1`, `n ≠ 2`.

Conventions: `prime(i) = Nat.nth Nat.Prime (i - 1)` (so `Nat.nth Nat.Prime 0 = 2`); the ratio is
taken in `ℚ`. With 0-indexed primes, `A007504(n) = Σ_{i<n} nth i` and
`A033955(n+1) = Σ_{k<n} (nth n mod nth k)`.
-/

namespace OMA.S_oeis_a165660

/-- A007504(n): the sum of the first `n` primes. -/
noncomputable def S (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, Nat.nth Nat.Prime i

/-- A033955(n+1): the sum of `prime(n+1) mod prime(k)` for `k = 1..n`. -/
noncomputable def R (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, Nat.nth Nat.Prime n % Nat.nth Nat.Prime k

theorem main : ∀ n : ℕ, 1 ≤ n → n ≠ 2 →
    2 ≤ (S n : ℚ) / (R n : ℚ) ∧ (S n : ℚ) / (R n : ℚ) < 3 := by
  sorry

end OMA.S_oeis_a165660
