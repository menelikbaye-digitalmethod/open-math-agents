import Mathlib

/-!
# OEIS A111677: Number of primes of the form k concatenated with 2n-1, with k < 2n-1

Source: https://oeis.org/A111677
Credit: Sudharsan Rajendiran

A111677(n) (offset 1) is the number of positive integers `k < 2n - 1` such that the decimal
concatenation of `k` and `2n - 1` is prime (e.g. for `2n - 1 = 9` the primes are 19, 29, 59, 79, 89,
so `a(5) = 5`). The OEIS entry conjectures (as corrected by R. J. Mathar, Aug 20 2007) that
`a(n) = 0` if and only if `n == 3 (mod 5)`.

The literal statement fails at `n = 1`, where `a(1) = 0` trivially because there is no positive
`k < 1`, while `1` is not `3 (mod 5)`; we therefore state the conjecture for `n >= 2`. (The direction
`n == 3 (mod 5) -> a(n) = 0` is elementary: then `2n - 1` ends in the digit 5.)

Conventions: the decimal concatenation of `k` and `m` is `k * 10^d + m`, where `d` is the number of
decimal digits of `m`, i.e. `(Nat.digits 10 m).length`; `k` ranges over `1 <= k < 2n - 1`.
-/

namespace OMA.S_oeis_a111677

/-- The decimal concatenation of `k` followed by `m`. -/
def concat (k m : ℕ) : ℕ := k * 10 ^ (Nat.digits 10 m).length + m

/-- A111677(n): the number of `k` with `1 <= k < 2n - 1` such that `concat k (2n - 1)` is prime. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Ico 1 (2 * n - 1)).filter fun k => (concat k (2 * n - 1)).Prime).card

theorem main : ∀ n : ℕ, 2 ≤ n → (a n = 0 ↔ n % 5 = 3) := by
  sorry

end OMA.S_oeis_a111677
