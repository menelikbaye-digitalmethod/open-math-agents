import OMAStatements.S_oeis_a278665
import Mathlib

open OMA.S_oeis_a278665 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a278665.main) := by
  rintro ⟨hX, hgf⟩
  generalize a = f at hgf hX
  have el : ∀ S : PowerSeries ℤ, S * (((1 - X) * (1 + X) * (1 - 10 * X) * (1 + X ^ 2))) =
      C 1 * (S * X ^ 0) + C (-10) * (S * X ^ 1) + C (-1) * (S * X ^ 4) + C 10 * (S * X ^ 5) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : (((1 + X - 99 * X ^ 2 - 99 * X ^ 3 - 100 * X ^ 4 + 9900 * X ^ 5 + 10000 * X ^ 6 - 1000000 * X ^ 7 + 1000000 * X ^ 10 : PowerSeries ℤ)) : PowerSeries ℤ) =
      X ^ 0 * C 1 + X ^ 1 * C 1 + X ^ 2 * C (-99) + X ^ 3 * C (-99) + X ^ 4 * C (-100) + X ^ 5 * C 9900 + X ^ 6 * C 10000 + X ^ 7 * C (-1000000) + X ^ 10 * C 1000000 := by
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
