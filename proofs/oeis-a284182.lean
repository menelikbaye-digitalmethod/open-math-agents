import OMAStatements.S_oeis_a284182
import Mathlib

/-! Comparing the coefficients of `X ^ 0, …, X ^ 13` in the generating-function identity
determines `a 0, …, a 13`, and the claimed recurrence fails at `n = 13`. -/

open OMA.S_oeis_a284182 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a284182.main) := by
  rintro ⟨hX, hgf⟩
  generalize a = f at hgf hX
  have el : ∀ S : PowerSeries ℤ, S * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + X ^ 2)) =
      C 1 * (S * X ^ 0) + C (-2) * (S * X ^ 1) + C (-1) * (S * X ^ 4) + C 2 * (S * X ^ 5) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : (1 - X + 3 * X ^ 2 - 5 * X ^ 3 + 18 * X ^ 4 + 4 * X ^ 5 - 8 * X ^ 6 - 16 * X ^ 7 - 64 * X ^ 8 - 256 * X ^ 9 + 1024 * X ^ 10 + 512 * X ^ 13 - 1024 * X ^ 14 : PowerSeries ℤ) =
      X ^ 0 * C 1 + X ^ 1 * C (-1) + X ^ 2 * C 3 + X ^ 3 * C (-5) + X ^ 4 * C 18 + X ^ 5 * C 4 + X ^ 6 * C (-8) + X ^ 7 * C (-16) + X ^ 8 * C (-64) + X ^ 9 * C (-256) + X ^ 10 * C 1024 + X ^ 13 * C 512 + X ^ 14 * C (-1024) := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [el, er] at hgf
  have h := fun n => congrArg (coeff n) hgf
  simp only [map_add, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at h
  have := hX 13 (by norm_num)
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5; have := h 6
  have := h 7; have := h 8; have := h 9; have := h 10; have := h 11; have := h 12; have := h 13
  norm_num at *
  omega
