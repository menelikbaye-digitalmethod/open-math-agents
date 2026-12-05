import Mathlib

/-!
# OEIS A294509: least value of pi(n*m) - pi(n)*pi(m) for 1 ≤ m ≤ n

Source: https://oeis.org/A294509
Credit: Sudharsan Rajendiran

A294509(n) is the least value of `pi(n*m) - pi(n)*pi(m)` for any positive `m ≤ n`, where `pi` is
the prime counting function (offset 1). Jonathan Sondow and Robert G. Wilson v conjectured
(Nov 06 2017) that `a(n) ≤ pi(n*m) - pi(n)*pi(m)` for all `m > n` if `n ≠ 5`.

Conventions: `pi` is `Nat.primeCounting`; the difference `f n m = pi(n*m) - pi(n)*pi(m)` is taken
in `ℤ`. `a n` is the minimum of `f n m` over `m ∈ [1, n]`, computed as `Finset.min` with values in
`WithTop ℤ` (it is a genuine integer for `n ≥ 1`), and the conjecture is stated for `n ≥ 1`,
`n ≠ 5`.
-/

namespace OMA.S_oeis_a294509

/-- `f n m = pi(n*m) - pi(n)*pi(m)`, in `ℤ`. -/
def f (n m : ℕ) : ℤ :=
  (Nat.primeCounting (n * m) : ℤ) - (Nat.primeCounting n : ℤ) * Nat.primeCounting m

/-- A294509(n): the least value of `f n m` for `1 ≤ m ≤ n` (as an element of `WithTop ℤ`). -/
def a (n : ℕ) : WithTop ℤ := ((Finset.Icc 1 n).image (f n)).min

/-- Conjecture: for `n ≠ 5`, `a(n) ≤ pi(n*m) - pi(n)*pi(m)` for all `m > n`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → n ≠ 5 → ∀ m : ℕ, n < m → a n ≤ (f n m : WithTop ℤ) := by
  sorry

end OMA.S_oeis_a294509
