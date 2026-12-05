import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Quadratic fields with moderately large fundamental units

Source: https://mathoverflow.net/questions/345726 (2019).
Credit: @yhay81

For a fundamental discriminant `d > 1` and `K_d = ℚ(√d)`, the question denotes by `ε_d` the
fundamental unit of `𝒪_{K_d}` (the smallest unit `> 1`) and notes "the trivial lower bound
`ε_d > √d`". A comment corrects this: the trivial lower bound is only
`ε_d ≥ (√(d - 4) + √d)/2`.

The failure of the stated bound is shown here for `d = 5`: there is a unit of the ring of
integers of `ℚ(√5)` strictly between `1` and `√5` (the golden ratio `(1 + √5)/2`), so the
fundamental unit `ε₅` is smaller than `√5`. Inside `ℝ`, an element of `𝒪_{ℚ(√5)}` is a real number
`a + b√5` (`a, b ∈ ℚ`) that is integral over `ℤ`, and it is a unit when its inverse is also
integral over `ℤ`.

Not stated here: the counting question `#{d ≤ X : d < ε_d < d²}`, the upper bound, and the
comment's corrected lower bound. (With the question's own description `ε_d = u_d + v_d √d`,
`u_d² - d v_d² = ±1`, for integers `u_d, v_d > 0`, the bound `> √d` does hold; that description
misses the half-integral units when `d ≡ 1 (mod 4)`.)
-/

namespace OMA.S_mo_345726

/-- `𝒪_{ℚ(√5)}` has a unit strictly between `1` and `√5`. -/
theorem main :
    ∃ u : ℝ, (∃ a b : ℚ, u = a + b * Real.sqrt 5) ∧ IsIntegral ℤ u ∧ IsIntegral ℤ u⁻¹ ∧
      1 < u ∧ u < Real.sqrt 5 := by
  sorry

end OMA.S_mo_345726
