import Mathlib

/-!
# OEIS A360379: antidiagonal of the Wythoff array containing prime(n)

Source: https://oeis.org/A360379
Credit: Sudharsan Rajendiran

A360379(n) (offset 1) is the number of the antidiagonal of the Wythoff array (A035513) that
includes prime(n). The entry conjectures that only a finite number of positive integers are
missing from the sequence, i.e. all but finitely many antidiagonals contain a prime.

Conventions: the Wythoff array is `W n k = F(k+1) * floor(n * phi) + (n - 1) * F(k)` for
`n, k ≥ 1` (the Mathematica program of the entry), with `phi` the golden ratio and `F` the
Fibonacci numbers. Antidiagonal `d ≥ 1` consists of the entries `W (d - k + 1) k` for
`1 ≤ k ≤ d`. Every positive integer occurs exactly once in the Wythoff array, so `a n` is the
least `d` whose antidiagonal contains `prime(n) = Nat.nth Nat.Prime (n - 1)`. The conjecture is
stated as finiteness of the set of positive integers `m` with `a n ≠ m` for all `n ≥ 1`.
-/

namespace OMA.S_oeis_a360379

/-- The Wythoff array `W(n, k) = F(k+1) * floor(n * phi) + (n - 1) * F(k)`, for `n, k ≥ 1`. -/
noncomputable def W (n k : ℕ) : ℕ :=
  Nat.fib (k + 1) * ⌊(n : ℝ) * Real.goldenRatio⌋₊ + (n - 1) * Nat.fib k

/-- A360379(n): the number of the antidiagonal of the Wythoff array containing prime(n). -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ k ∈ Finset.Icc 1 d, W (d - k + 1) k = Nat.nth Nat.Prime (n - 1)}

theorem main : Set.Finite {m : ℕ | 0 < m ∧ ∀ n : ℕ, 1 ≤ n → a n ≠ m} := by
  sorry

end OMA.S_oeis_a360379
