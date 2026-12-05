import Mathlib

/-!
# A337536: Nine-free numbers.

Source: https://oeis.org/A337536
Name: numbers `k` for which there are only two bases `b`, namely
`2` and `k + 1`, in which the digits of `k` contain the digit `b - 1`.

Conjecture (David A. Corneth): this sequence is finite (and the
listed terms are complete); if a ninth term exists it exceeds `10^100`.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

For `k >= 2` the base-`2` expansion contains the digit `1 = 2 - 1`,
and for `b > k + 1` the expansion of `k` is the single digit `k`,
which is different from `b - 1`; the base `b = k + 1` always has
digit `k = b - 1`.  Hence the defining condition is equivalent to
saying that no base `b` with `3 <= b <= k` contains the digit `b - 1`
in the expansion of `k`.  The definition was simulated independently
and reproduces exactly the eight known terms, with no further term
up to `50000`.  The body stays `sorry`; a person reviews the
translation before merging.
-/

namespace OMA.S_oeis_a337536

/-- `hasMaxDigit k b` says that the base-`b` expansion of `k` contains
the digit `b - 1`. -/
def hasMaxDigit (k b : ℕ) : Prop := ∃ d ∈ Nat.digits b k, d = b - 1

/-- `isTerm k` formalizes the OEIS condition: `k >= 2` and no base
`b` with `3 <= b <= k` contains the digit `b - 1`. -/
def isTerm (k : ℕ) : Prop :=
  2 ≤ k ∧ ∀ b : ℕ, 3 ≤ b → b ≤ k → ¬ hasMaxDigit k b

/-- Conjecture: only finitely many such `k` exist. -/
theorem main : ∃ N : ℕ, ∀ k : ℕ, isTerm k → k ≤ N := by
  sorry

end OMA.S_oeis_a337536
