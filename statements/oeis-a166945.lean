import Mathlib

/-!
# OEIS A166945: Records of first differences of A166944

Source: https://oeis.org/A166945
Credit: Sudharsan Rajendiran

A166944 (offset 1): `a(1) = 2`; `a(n) = a(n-1) + gcd(n, a(n-1))` if `n` is even, and
`a(n) = a(n-1) + gcd(n-2, a(n-1))` if `n` is odd. A166945 lists the records of the first
differences `a(n) - a(n-1)`: `2, 3, 7, 13, 43, 139, ...`. The entry (Vladimir Shevelev)
conjectures that each term is the greater of a pair of twin primes (A006512). Taken literally this
fails for the first two terms `2` and `3`; the companion entry A166944 states the conjecture as
every record of the differences that is more than `5` being the greater of twin primes, and we state
that version: every record difference `d > 5` has `d` and `d - 2` both prime.

Conventions: `a 0 = 0` is a placeholder outside the offset; for `n ≥ 2` the difference is
`diff n = a n - a (n-1)` (in `ℕ`, as `a` is increasing), and `n` is a record position if
`diff k < diff n` for all `2 ≤ k < n`.
-/

namespace OMA.S_oeis_a166945

/-- A166944(n) for `n ≥ 1`. For odd `n + 2`, the gcd is taken with `(n + 2) - 2 = n`. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | n + 2 => a (n + 1) + Nat.gcd (if Even (n + 2) then n + 2 else n) (a (n + 1))

/-- The first difference `a(n) - a(n-1)`. -/
def diff (n : ℕ) : ℕ := a n - a (n - 1)

theorem main : ∀ n : ℕ, 2 ≤ n → (∀ k : ℕ, 2 ≤ k → k < n → diff k < diff n) → 5 < diff n →
    Nat.Prime (diff n) ∧ Nat.Prime (diff n - 2) := by
  sorry

end OMA.S_oeis_a166945
