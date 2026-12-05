import Mathlib

/-!
# OEIS A122955: powers of 5 with more digits but a smaller digit sum than the previous power

Source: https://oeis.org/A122955
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

The sequence lists the numbers `k` such that, although the number of digits in `5^k` is larger,
the sum of the digits is less than that of the previous power of `5`, `5^(k-1)` (offset 1:
`5, 11, 12, 13, 19, 25, 28, 29, 33, 35, …`; e.g. `5^11 = 48828125` has `8` digits and digit sum
`38`, while `5^10 = 9765625` has `7` digits and digit sum `40`). The entry states the conjecture
(Greathouse, 2010): the natural density is `log 5 / log 100`.

Conventions:
* Digits are decimal digits, `Nat.digits 10`; the number of digits is the length of that list
  and the digit sum is its sum. The terms are the `k ≥ 1` (so that `5^(k-1)` is a power of `5`).
* Natural density: the number of terms `≤ N`, divided by `N`, tends to `log 5 / log 100` as
  `N → ∞` (natural logarithms; the quotient does not depend on the base).
-/

namespace OMA.S_oeis_a122955

open Filter Topology

/-- `k` is a term: `k ≥ 1`, `5^k` has more decimal digits than `5^(k-1)`, and a smaller digit
sum. -/
def IsTerm (k : ℕ) : Prop :=
  1 ≤ k ∧ (Nat.digits 10 (5 ^ (k - 1))).length < (Nat.digits 10 (5 ^ k)).length ∧
    (Nat.digits 10 (5 ^ k)).sum < (Nat.digits 10 (5 ^ (k - 1))).sum

/-- The number of terms `≤ N`. -/
noncomputable def termCount (N : ℕ) : ℕ :=
  by classical exact ((Finset.range (N + 1)).filter IsTerm).card

/-- The conjecture stated in the entry: the natural density of the sequence is
`log 5 / log 100`. -/
theorem main :
    Tendsto (fun N : ℕ => (termCount N : ℝ) / N) atTop (𝓝 (Real.log 5 / Real.log 100)) := by
  sorry

end OMA.S_oeis_a122955
