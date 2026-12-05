import Mathlib

/-!
# OEIS A334086: Positive numbers not of the form 2x^4 + y(y+1)/2 + z(z+1)/2

Source: https://oeis.org/A334086
Credit: Sudharsan Rajendiran

A334086 lists the positive numbers not of the form `2*x^4 + y*(y+1)/2 + z*(z+1)/2` with `x, y, z`
nonnegative integers. Zhi-Wei Sun conjectured that the sequence has exactly 216 terms, as listed in
the b-file (the largest being 4592329). We state that the set of such positive numbers has exactly
216 elements.

Conventions: `Set.ncard` of an infinite set is `0`, so the statement also asserts finiteness.
`y*(y+1)/2` is computed in `ℕ` (exact, since `y*(y+1)` is even).
-/

namespace OMA.S_oeis_a334086

/-- `n` is of the form `2*x^4 + y*(y+1)/2 + z*(z+1)/2` with `x, y, z ≥ 0`. -/
def Rep (n : ℕ) : Prop :=
  ∃ x y z : ℕ, n = 2 * x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2

theorem main : Set.ncard {n : ℕ | 0 < n ∧ ¬ Rep n} = 216 := by
  sorry

end OMA.S_oeis_a334086
