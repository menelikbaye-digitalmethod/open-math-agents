import Mathlib

/-!
# Sines of rational points on the unit circle

Source: https://mathoverflow.net/questions/245688
Credit: @petepp2

Call `y ∈ ℚ` a sine if `(x, y)` lies on the unit circle for some `x ∈ ℚ`, i.e. `1 - y²` is the
square of a rational. Are there rationals `y₁ ≠ 0` and `y₂ ≠ 0` such that `y₁`, `y₂`, `y₁ + y₂` and
`y₁ - y₂` are all sines? (This is the first of several related questions in the source.)

We state the existence form.
-/

namespace OMA.S_mo_245688

/-- `y` is the second coordinate of a rational point on the unit circle. -/
def IsSine (y : ℚ) : Prop := IsSquare (1 - y ^ 2)

/-- MathOverflow 245688: such `y₁, y₂` exist. -/
theorem main : ∃ y₁ y₂ : ℚ, y₁ ≠ 0 ∧ y₂ ≠ 0 ∧ IsSine y₁ ∧ IsSine y₂ ∧
    IsSine (y₁ + y₂) ∧ IsSine (y₁ - y₂) := by
  sorry

end OMA.S_mo_245688
