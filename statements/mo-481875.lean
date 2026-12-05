import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Solving the Bring quintic using the Ramanujan $g$- and $G$-functions?

Source: https://mathoverflow.net/questions/481875
Credit: @yhay81

The question recalls Ramanujan's class invariant `g₅₈ = √((5 + √29)/2)` and the identity
`2^6 (g₅₈^12 + g₅₈^(-12))^2 = 396^4`, whose right side is the `396^4` in Ramanujan's series
for `1/π`.

Stated here: that identity, for the real number `g = √((5 + √29)/2)`.

Not stated here: that this number is the value of Ramanujan's `g`-function at `τ = √-10`,
the series for `1/π`, and the question about solving the Bring quintic.
-/

namespace OMA.S_mo_481875

/-- With `g = √((5 + √29)/2)`, `2^6 (g^12 + g^(-12))^2 = 396^4`. -/
theorem main :
    2 ^ 6 * (Real.sqrt ((5 + Real.sqrt 29) / 2) ^ (12 : ℤ) +
      Real.sqrt ((5 + Real.sqrt 29) / 2) ^ (-12 : ℤ)) ^ 2 = (396 : ℝ) ^ 4 := by
  sorry

end OMA.S_mo_481875
