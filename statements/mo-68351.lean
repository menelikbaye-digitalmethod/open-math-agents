import Mathlib

/-!
# Least prime factor in a sequence of `2n` consecutive integers

Source: https://mathoverflow.net/questions/68351 (asked by Larry Freeman)

The question asks whether a sequence of `2n` consecutive integers (for example
`101, 102, ..., 100 + 2n`) always contains at least one integer whose least prime factor
is greater than `n`.

Formalization notes:
* The consecutive integers are `m, m + 1, ..., m + 2n - 1` with `m ≥ 1`, and `n ≥ 1`.
* The least prime factor is `Nat.minFac`.
* `main` is the affirmative claim, for every `n ≥ 1` and every starting point `m ≥ 1`.
-/

namespace OMA.S_mo_68351

/-- Every run of `2n` consecutive positive integers contains one whose least prime factor
exceeds `n`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, 1 ≤ m →
    ∃ i : ℕ, i < 2 * n ∧ n < Nat.minFac (m + i) := by
  sorry

end OMA.S_mo_68351
