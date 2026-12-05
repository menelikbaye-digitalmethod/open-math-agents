import OMAStatements.S_oeis_a054391
import Mathlib

open OMA.S_oeis_a054391

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a054391.main := by
  intro Sq A M B h0 hSq hA hM hB
  have hX2 : (2 : PowerSeries ℚ) * X ^ 2 ≠ 0 := by
    have h2 : (2 : PowerSeries ℚ) ≠ 0 := by
      intro h
      have := congrArg PowerSeries.constantCoeff h
      rw [map_ofNat, map_zero] at this
      norm_num at this
    exact mul_ne_zero h2 (pow_ne_zero _ PowerSeries.X_ne_zero)
  have hD : D Sq ≠ 0 := by
    intro h
    rw [h] at hA
    apply hX2
    linear_combination hA
  have hW : (1 - 2 * X - X ^ 2 * M : PowerSeries ℚ) ≠ 0 := by
    intro h
    rw [h] at hB
    simp at hB
  have hprod : (2 * X ^ 2 * M - 1 + X - Sq) * (2 * X ^ 2 * M - 1 + X + Sq) = 0 := by
    linear_combination (-4 * X ^ 2) * hM - hSq
  have hu : 2 * X ^ 2 * M - 1 + X + Sq = 0 := by
    rcases mul_eq_zero.1 hprod with h | h
    · have := congrArg PowerSeries.constantCoeff h
      simp [h0] at this
      norm_num at this
    · exact h
  unfold D at hD hA
  constructor
  · apply mul_left_cancel₀ hD
    apply mul_right_cancel₀ hW
    linear_combination ((1 - X - X ^ 2 * B) * (1 - 2 * X - X ^ 2 * M)) * hA
      - ((2 * X ^ 2 - 3 * X + 1 - Sq) - 2 * X ^ 2) * X ^ 2 * hB
      + (X - X ^ 2 - X ^ 3 * M) * hu + (-2 * X ^ 3) * hM
  · apply mul_left_cancel₀ hD
    linear_combination (1 - X * M - (X * M) ^ 3) * hA
      + (X * M) * hu + (2 * X ^ 2 - 2 * X ^ 3 * M) * hM
