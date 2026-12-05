import Mathlib

/-!
# A331859: where the collision count differs from floor(Pi sqrt(n)), it sets a record

Source: https://oeis.org/A331859
Credit: @marcusbuffett

A block of mass `n` slides toward a stationary block of mass `1` in front of a wall; `a(n)` is
the total number of elastic collisions. The entry's formula (Galperin's count) is
`a(n) = ceiling(Pi/arctan(sqrt(1/n))) - 1`, which is used here as the definition.

Conjecture (entry comment): the values of `n` for which `a(n) != A121854(n)` form a subset of
A331903, where `A121854(n) = floor(Pi*sqrt(n))` and A331903 lists the positions of records in
A331859, i.e. the `n >= 1` with `a(k) < a(n)` for all `1 <= k < n`.
-/

namespace OMA.S_oeis_a331859

open Real

/-- A331859, by its formula: `a(n) = ceiling(Pi/arctan(sqrt(1/n))) - 1`. -/
noncomputable def a (n : ℕ) : ℤ := ⌈π / arctan (√(1 / (n : ℝ)))⌉ - 1

/-- Every `n >= 1` with `a(n) != floor(Pi*sqrt(n))` is a record position of `a`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → a n ≠ ⌊π * √(n : ℝ)⌋ → ∀ k : ℕ, 1 ≤ k → k < n → a k < a n := by
  sorry

end OMA.S_oeis_a331859
