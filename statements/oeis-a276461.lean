import Mathlib

/-!
# A276461: Infinitely many primes made from one more `1` than `2`

Source: https://oeis.org/A276461

The sequence lists primes whose decimal digits are `k + 1` copies of the digit `1` and `k`
copies of the digit `2`, for some positive integer `k`. The order of the digits is arbitrary.
The entry conjectures that the sequence is infinite.

## Formalization choices

* `Nat.digits 10 p` is the list of decimal digits of a natural number, in little-endian order.
* The order does not matter in this entry, so the statement uses digit counts and separately
  excludes every decimal digit other than `1` and `2`.
-/

namespace OMA.S_oeis_a276461

/-- A prime is a term of A276461 if its decimal digits are `k + 1` ones and `k` twos. -/
def IsTerm (p : ℕ) : Prop :=
  p.Prime ∧
    ∃ k : ℕ, 1 ≤ k ∧
      (Nat.digits 10 p).count 1 = k + 1 ∧
      (Nat.digits 10 p).count 2 = k ∧
      ∀ d ∈ Nat.digits 10 p, d = 1 ∨ d = 2

/-- The conjecture recorded in A276461. -/
theorem main : Set.Infinite {p : ℕ | IsTerm p} := by
  sorry

end OMA.S_oeis_a276461
