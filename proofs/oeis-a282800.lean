import OMAStatements.S_oeis_a282800
import Mathlib

open OMA.S_oeis_a282800 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a282800.main) := by
  rintro ⟨hX, hgf⟩
  rw [show ∀ S : ℤ⟦X⟧, S * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X)) = S - 101 • (S * X ^ 2) + 100 • (S * X ^ 4) from fun S => by simp; ring,
    show ((1 + 2 * X) * (1 - X + 12 * X ^ 2 - 25 * X ^ 3 + 50 * X ^ 4) : ℤ⟦X⟧) = 1 + X + 10 • X ^ 2 - X ^ 3 + 100 • X ^ 5 by simp; ring] at hgf
  have h := congrArg (coeff 5) hgf
  simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', coeff_mk, coeff_X_pow, coeff_X, coeff_one] at h
  have := hX 5 (by norm_num)
  simp at h this
  omega
