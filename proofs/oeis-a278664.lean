import OMAStatements.S_oeis_a278664
import Mathlib

open OMA.S_oeis_a278664 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a278664.main) := by
  rintro ⟨hX, hgf⟩
  generalize a = f at hgf hX
  have el : ∀ S : PowerSeries ℤ, S * (((1 - X) * (1 - 10 * X) * (1 + 10 * X) * (1 + 100 * X ^ 2))) =
      C 1 * (S * X ^ 0) + C (-1) * (S * X ^ 1) + C (-10000) * (S * X ^ 4) + C 10000 * (S * X ^ 5) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : (((1 + 10 * X + 99 * X ^ 2 + 990 * X ^ 3 - 100 * X ^ 4 - 990 * X ^ 5 + 100 * X ^ 6 - 10 * X ^ 7 + 10000 * X ^ 10 : PowerSeries ℤ)) : PowerSeries ℤ) =
      X ^ 0 * C 1 + X ^ 1 * C 10 + X ^ 2 * C 99 + X ^ 3 * C 990 + X ^ 4 * C (-100) + X ^ 5 * C (-990) + X ^ 6 * C 100 + X ^ 7 * C (-10) + X ^ 10 * C 10000 := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [el, er] at hgf
  have h := fun n => congrArg (coeff n) hgf
  simp only [map_add, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at h
  have := hX 10 (by norm_num)
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5; have := h 6
  have := h 7; have := h 8; have := h 9; have := h 10
  norm_num at *
  omega
