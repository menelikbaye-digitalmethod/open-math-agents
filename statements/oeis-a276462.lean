import Mathlib

/-!
# A276462: Infinitely many ordered digit-pattern primes

Source: https://oeis.org/A276462

The sequence lists primes whose decimal representation consists of `k` copies of the digit `2`
followed by `k + 1` copies of the digit `1`, for some positive integer `k`. The entry conjectures
that the sequence is infinite.

## Formalization choices

* `R_k = (10^k - 1) / 9` is the repunit with `k` decimal digits equal to `1`.
* The displayed digit pattern is stated by the equivalent closed form
  `2 * R_k * 10^(k + 1) + R_(k + 1)`, also used in the OEIS program.
-/

namespace OMA.S_oeis_a276462

/-- The repunit with `k` decimal digits equal to `1`. -/
def repunit (k : ℕ) : ℕ := (10 ^ k - 1) / 9

/-- A prime is a term of A276462 if it has the stated ordered digit pattern. -/
def IsTerm (p : ℕ) : Prop :=
  p.Prime ∧ ∃ k : ℕ, 1 ≤ k ∧
    p = 2 * repunit k * 10 ^ (k + 1) + repunit (k + 1)

/-- The conjecture recorded in A276462. -/
theorem main : Set.Infinite {p : ℕ | IsTerm p} := by
  sorry

end OMA.S_oeis_a276462
