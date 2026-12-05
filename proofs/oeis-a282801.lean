import OMAStatements.S_oeis_a282801
import Mathlib

open OMA.S_oeis_a282801 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a282801.main) := by
  rintro ⟨hX, hgf⟩
  rw [show ∀ S : PowerSeries ℤ, S * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X)) = S - 101 • (S * X ^ 2) + 100 • (S * X ^ 4) from fun S => by simp only [nsmul_eq_mul]; push_cast; ring,
    show (1 + 10 * X + 10 * X ^ 2 - 1000 * X ^ 3 + 1000 * X ^ 5 : PowerSeries ℤ) = 1 + 10 • X ^ 1 + 10 • X ^ 2 - 1000 • X ^ 3 + 1000 • X ^ 5 by simp only [nsmul_eq_mul]; push_cast; ring] at hgf
  have h := congrArg (coeff 5) hgf
  simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', coeff_mk, coeff_X_pow, coeff_one] at h
  norm_num at h
  have := hX 5 (by norm_num)
  simp at this
  linarith
