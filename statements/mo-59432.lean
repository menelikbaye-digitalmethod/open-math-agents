import Mathlib

/-!
# Sumset size bounds for finite sets of integers

Source: https://mathoverflow.net/questions/59432
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question opens with the elementary bounds for a finite set `A` of integers with `n` elements:
`2n - 1 <= |A + A| <= n (n + 1) / 2`. The growth exponent asked about afterwards is not
formalized; only these two stated bounds are.

Formalization notes:
* `A` is a nonempty `Finset ℤ`; `n = A.card`. The upper bound `|A+A| <= n(n+1)/2` is written
  without division as `2 * |A+A| <= n * (n+1)` (equivalent, since `n(n+1)` is even).
* Controls: `A = {0, 1, 2}` gives `A + A = {0,...,4}` with `5 = 2*3 - 1`; `A = {1, 2, 4}` gives
  `6 = 3*4/2` sums.
-/

open Pointwise

namespace OMA.S_mo_59432

theorem main : ∀ A : Finset ℤ, A.Nonempty →
    2 * A.card - 1 ≤ (A + A).card ∧ 2 * (A + A).card ≤ A.card * (A.card + 1) := by sorry

end OMA.S_mo_59432
