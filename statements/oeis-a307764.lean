import Mathlib

/-!
# OEIS A307764: same distinct prime factors after deleting any single digit

Source: https://oeis.org/A307764
Credit: Sudharsan Rajendiran

A307764 lists, in increasing order, the numbers `m` whose distinct prime factors are exactly the
same as the distinct prime factors of each of the numbers obtained by deleting any single digit in
the decimal expansion of `m`. The entry conjectures that `a(3n-2) = 25 * 10^(n+1)`,
`a(3n-1) = 36 * 10^(n+1)` and `a(3n) = 96 * 10^(n+1)` for `n ≥ 1`.

Conventions: offset 1, `a n := Nat.nth IsTerm (n - 1)` (`Nat.nth` is 0-indexed). Deleting the
digit at position `i` is `Nat.ofDigits 10 ((Nat.digits 10 m).eraseIdx i)` (digits are
little-endian; leading zeros of the result simply disappear, e.g. deleting the 2 of 2500 gives
500). We require `10 ≤ m` so that there is something left after deleting a digit (this excludes
the vacuous case `m = 1`; the smallest term is 2500).
-/

namespace OMA.S_oeis_a307764

/-- The number obtained from `m` by deleting its decimal digit at (little-endian) position `i`. -/
def delDigit (m i : ℕ) : ℕ := Nat.ofDigits 10 ((Nat.digits 10 m).eraseIdx i)

/-- Membership in A307764. -/
def IsTerm (m : ℕ) : Prop :=
  10 ≤ m ∧ ∀ i < (Nat.digits 10 m).length, (delDigit m i).primeFactors = m.primeFactors

/-- A307764(n), offset 1. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsTerm (n - 1)

/-- Conjecture: the terms come in triples `25, 36, 96` times `10^(n+1)`. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    a (3 * n - 2) = 25 * 10 ^ (n + 1) ∧ a (3 * n - 1) = 36 * 10 ^ (n + 1) ∧
      a (3 * n) = 96 * 10 ^ (n + 1) := by
  sorry

end OMA.S_oeis_a307764
