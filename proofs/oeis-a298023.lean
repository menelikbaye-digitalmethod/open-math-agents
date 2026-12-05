import OMAStatements.S_oeis_a298023
import Mathlib

open PowerSeries OMA.S_oeis_a298023

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a298023.main) := by
  intro h
  obtain ⟨hg, hr⟩ := h
  have r8 : a 8 = 2 * a 7 - a 6 + a 5 - 2 * a 4 + a 3 := hr 8 (by norm_num)
  have e1 : mk a * ((1 - X) ^ 3 * (1 + X + X ^ 2)) =
      mk a * X ^ 0 - mk a * X ^ 1 - mk a * X ^ 1 + mk a * X ^ 2
      - mk a * X ^ 3 + mk a * X ^ 4 + mk a * X ^ 4 - mk a * X ^ 5 := by
    ring
  have e2 : (1 + 2 * X + 4 * X ^ 2 + 4 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 - 2 * X ^ 8 : PowerSeries ℤ) =
      1 + X + X + X ^ 2 + X ^ 2 + X ^ 2 + X ^ 2 + X ^ 3 + X ^ 3 + X ^ 3 + X ^ 3
        + X ^ 4 + X ^ 4 + X ^ 4 + X ^ 5 + X ^ 5 - X ^ 8 - X ^ 8 := by
    ring
  have hc := congrArg (coeff 8) hg
  simp only [e1, e2] at hc
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_X_pow, coeff_one, coeff_X, coeff_mk] at hc
  norm_num at hc
  omega
