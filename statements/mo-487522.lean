import Mathlib

/-!
# A CM j-invariant at algebraic-integer distance from 1729

The question asks whether every algebraic number `j₀` that is not a CM j-invariant admits a CM
j-invariant `j` with `(j - j₀)⁻¹` an algebraic integer, and gives the example `j₀ = 1729`,
`j = 1728` (the j-invariant of the CM curve `y² = x³ - x`). Formalized here: that example:
`(1728 - 1729)⁻¹` is an algebraic integer.

Source: https://mathoverflow.net/questions/487522
-/

namespace OMA.S_mo_487522

theorem main : IsIntegral ℤ (((1728 : ℂ) - 1729)⁻¹) := by
  sorry

end OMA.S_mo_487522
