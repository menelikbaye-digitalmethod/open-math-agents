import Mathlib

/-!
# OEIS A294508: triangle T(n,m) = pi(n*m) - pi(n)*pi(m)

Source: https://oeis.org/A294508
Credit: Sudharsan Rajendiran

A294508 is the triangle `T(n,m) = pi(n*m) - pi(n)*pi(m)` for `n > 0` and `0 < m ≤ n`, where `pi` is
the prime counting function (offset 1). Jonathan Sondow and Robert G. Wilson v conjectured
(Nov 06 2017) that `min_{1≤m≤n} T(n,m) ≤ T(n,M)` for all `M > n` if `n ≠ 5`.

Conventions: `pi` is `Nat.primeCounting`; `f n m = pi(n*m) - pi(n)*pi(m)` (the formula `T(n,m)`,
evaluated also for `m > n`) is taken in `ℤ`. `rowMin n` is the minimum of `f n m` over `m ∈ [1, n]`, computed as `Finset.min` with values in
`WithTop ℤ` (it is a genuine integer for `n ≥ 1`), and the conjecture is stated for `n ≥ 1`,
`n ≠ 5`.
-/

namespace OMA.S_oeis_a294508

/-- `f n m = T(n,m) = pi(n*m) - pi(n)*pi(m)`, in `ℤ`. -/
def f (n m : ℕ) : ℤ :=
  (Nat.primeCounting (n * m) : ℤ) - (Nat.primeCounting n : ℤ) * Nat.primeCounting m

/-- `min_{1≤m≤n} T(n,m)` (as an element of `WithTop ℤ`). -/
def rowMin (n : ℕ) : WithTop ℤ := ((Finset.Icc 1 n).image (f n)).min

/-- Conjecture: for `n ≠ 5`, `min_{1≤m≤n} T(n,m) ≤ T(n,M)` for all `M > n`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → n ≠ 5 → ∀ M : ℕ, n < M → rowMin n ≤ (f n M : WithTop ℤ) := by
  sorry

end OMA.S_oeis_a294508
