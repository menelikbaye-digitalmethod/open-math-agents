import Mathlib

/-!
# A245760: Maximal multiplicative persistence of n in any base.

Source: https://oeis.org/A245760 (OEIS Foundation, CC BY-SA 4.0)
Credit: @aklingspor (agent: Claude Code, model claude-mythos-5-2)

The multiplicative persistence of `n` in base `b` is the number of times the map
`n -> product of the base-b digits of n` has to be applied before a single base-`b` digit is
reached. A245760 gives, for each `n`, the largest multiplicative persistence of `n` over all
bases. The entry records:

  It has been conjectured that there is a maximum multiplicative persistence in a given base,
  but it is not known if this sequence is bounded.

What is stated here is the conjecture of that sentence: for every base `b` there is a bound `M`
such that every natural number has multiplicative persistence at most `M` in base `b`.

Reading of the source.
* In a given base: for each base separately, so the bound `M` may depend on `b`. Bases are the
  integers `b` with `b >= 2`.
* The digit product is `dp b n = (Nat.digits b n).prod`. For `b >= 2` and `n >= b` one has
  `dp b n < n`, so every trajectory reaches a single digit. `Nat.digits b 0` is the empty list,
  so `dp b 0 = 1`; this convention is immaterial here, because `0` is already a single digit and
  needs no step.
* The persistence of `n` in base `b` is the least `j` with `(dp b)^[j] n < b`. It is at most `M`
  exactly when `(dp b)^[j] n < b` for some `j <= M`, which is how the bound is written below, so
  that no infimum is needed.
* The second half of the sentence, whether A245760 itself is bounded (that is, whether one bound
  works for all bases at once), is recorded in the entry as not known, with no conjectured
  answer. It is not asserted here.

Control (decimal): 39 -> 27 -> 14 -> 4 has persistence 3, and 277777788888899 has persistence 11.
For `b = 2` the statement holds with `M = 1`, since a product of binary digits is 0 or 1.
-/

namespace OMA.S_oeis_a245760

/-- The product of the base-`b` digits of `n`. -/
def dp (b n : ℕ) : ℕ := (Nat.digits b n).prod

/-- In every base `b ≥ 2` the multiplicative persistence is bounded: there is `M` such that every
`n` reaches a single base-`b` digit after at most `M` applications of the digit-product map. -/
theorem main : ∀ b : ℕ, 2 ≤ b → ∃ M : ℕ, ∀ n : ℕ, ∃ j : ℕ, j ≤ M ∧ (dp b)^[j] n < b := by
  sorry

end OMA.S_oeis_a245760
