import OMAStatements.S_oeis_a008909
import Mathlib

/-!
OEIS A008909. Eliminating the auxiliary series: `D4 * (X * G - 1) = -1` and `D3 * D4 = D4 - X` give
`D3 = 1 - X + X ^ 2 * G`, and the remaining three relations give
`(1 - G) * (D3 - X - X * D3) = D3 - X`. Together this is a quadratic equation for `G`. With
`(1 - X) * A = X * (1 - X - G)` the series in the claim is `U = 2 X ^ 2 G - X ^ 2 - 2 X + 1`, and
`(1 - X) * (U ^ 2 - (X ^ 4 + 2 X ^ 2 - 4 X + 1))` is a multiple of that quadratic equation; the
factor `1 - X` is not a zero divisor.
-/

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a008909.main := by
  rintro G A ⟨_, D1, D2, D3, D4, _, _, _, _, e4, e3, e2, e1, e0⟩ hA
  have c2 : (C 2 : PowerSeries ℚ) = 2 := map_ofNat C 2
  have c4 : (C 4 : PowerSeries ℚ) = 4 := map_ofNat C 4
  rw [c2, c4]
  have hD3 : D3 = 1 - X + X ^ 2 * G := by
    linear_combination (D3 - 1) * e4 - (X * G - 1) * e3
  have hT : (1 - G) * (D3 - X - X * D3) = D3 - X := by
    linear_combination -(1 - G) * D3 * e1 + (D3 - X) * e0 + ((1 - G) * D1 - (1 - G)) * e2
  rw [hD3] at hT
  have hU : (2 * X ^ 2 - 2 * X) * A - (2 * X ^ 3 - X ^ 2 + 2 * X - 1) =
      2 * X ^ 2 * G - X ^ 2 - 2 * X + 1 := by
    linear_combination (-2 * X) * hA
  rw [hU]
  have hne : (1 - X : PowerSeries ℚ) ≠ 0 := by
    intro h
    have := congrArg PowerSeries.constantCoeff h
    simp at this
  apply mul_left_cancel₀ hne
  linear_combination (-4 * X ^ 2) * hT
