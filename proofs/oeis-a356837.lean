import OMAStatements.S_oeis_a356837
import Mathlib

namespace OMA.A356837proof
open OMA.S_oeis_a356837 PowerSeries

theorem Q_eq : ((X - 1) * (-X ^ 6 + 12 * X ^ 5 + X ^ 4 + 30 * X ^ 3 + X ^ 2 + 12 * X - 1) :
    PowerSeries ℤ) = 1 - C 13 * X^1 + C 11 * X^2 - C 29 * X^3 + C 29 * X^4 - C 11 * X^5 +
      C 13 * X^6 - X^7 := by
  simp only [map_ofNat]
  ring

theorem R_eq : ((X + 1) * (X ^ 6 + 6 * X ^ 5 + 5 * X ^ 4 + 18 * X ^ 3 + 5 * X ^ 2 + 6 * X + 1) :
    PowerSeries ℤ) = 1 + C 7 * X^1 + C 11 * X^2 + C 23 * X^3 + C 23 * X^4 + C 11 * X^5 +
      C 7 * X^6 + X^7 := by
  simp only [map_ofNat]
  ring

theorem thm : type_of% @OMA.S_oeis_a356837.main := by
  rw [Q_eq, R_eq]
  ext k
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, mul_left_comm (mk a) (C _),
    coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_X_pow, coeff_C, coeff_one]
  rcases Nat.lt_or_ge k 8 with h | h
  · interval_cases k <;> simp [a]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 8 := ⟨k - 8, by omega⟩
    have hr : a (j + 8) = 13 * a (j + 7) - 11 * a (j + 6) + 29 * a (j + 5) - 29 * a (j + 4) +
      11 * a (j + 3) - 13 * a (j + 2) + a (j + 1) := rfl
    simp only [show 1 ≤ j + 8 by omega, show 2 ≤ j + 8 by omega, show 3 ≤ j + 8 by omega,
      show 4 ≤ j + 8 by omega, show 5 ≤ j + 8 by omega, show 6 ≤ j + 8 by omega,
      show 7 ≤ j + 8 by omega, if_true, show j + 8 ≠ 0 by omega, show j + 8 ≠ 1 by omega,
      show j + 8 ≠ 2 by omega, show j + 8 ≠ 3 by omega, show j + 8 ≠ 4 by omega,
      show j + 8 ≠ 5 by omega, show j + 8 ≠ 6 by omega, show j + 8 ≠ 7 by omega, if_false,
      show j + 8 - 1 = j + 7 by omega, show j + 8 - 2 = j + 6 by omega,
      show j + 8 - 3 = j + 5 by omega, show j + 8 - 4 = j + 4 by omega,
      show j + 8 - 5 = j + 3 by omega, show j + 8 - 6 = j + 2 by omega,
      show j + 8 - 7 = j + 1 by omega, show j + 1 ≠ 0 by omega, show j + 2 ≠ 0 by omega,
      show j + 3 ≠ 0 by omega, show j + 4 ≠ 0 by omega, show j + 5 ≠ 0 by omega,
      show j + 6 ≠ 0 by omega, show j + 7 ≠ 0 by omega] at hr ⊢
    linarith

end OMA.A356837proof

theorem OMA.solution : type_of% @OMA.S_oeis_a356837.main := OMA.A356837proof.thm
