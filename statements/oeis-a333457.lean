import Mathlib

/-!
# OEIS A333457: smallest number with exactly n Moran-number divisors

Source: https://oeis.org/A333457
Credit: Sudharsan Rajendiran

`m` is a Moran number if `m / (sum of digits of m)` is prime (A001101). A333457(n) is the smallest
number with exactly `n` divisors that are Moran numbers, or `-1` if no such number exists
(offset 1): `18, 42, 84, 126, 252, ...`. The entry states two conjectures:
1. for every `n` there is at least one number `k` with exactly `n` divisors that are Moran numbers;
2. the terms are divisible by `6`.
We state both for all `n ≥ 1`, the second as: the least positive `k` with exactly `n` Moran
divisors is divisible by `6`.

Conventions: `m` is a Moran number iff `m > 0`, the base-10 digit sum `s` of `m` divides `m`, and
`m / s` is prime; `k` is a positive integer.
-/

namespace OMA.S_oeis_a333457

/-- `m` is a Moran number: `m / digitsum(m)` is a prime (with exact division). -/
def IsMoran (m : ℕ) : Prop :=
  0 < m ∧ (Nat.digits 10 m).sum ∣ m ∧ (m / (Nat.digits 10 m).sum).Prime

instance : DecidablePred IsMoran := fun m => by unfold IsMoran; infer_instance

/-- The number of divisors of `k` that are Moran numbers. -/
def moranDivCount (k : ℕ) : ℕ := ((Nat.divisors k).filter IsMoran).card

theorem main :
    (∀ n ≥ 1, ∃ k : ℕ, 0 < k ∧ moranDivCount k = n) ∧
      (∀ n ≥ 1, ∀ k : ℕ, 0 < k → moranDivCount k = n →
        (∀ j, 0 < j → j < k → moranDivCount j ≠ n) → 6 ∣ k) := by
  sorry

end OMA.S_oeis_a333457
