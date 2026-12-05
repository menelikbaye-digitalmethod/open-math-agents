import OMAStatements.S_oeis_a299286
import Mathlib

namespace OMA.A299286proof
open OMA.S_oeis_a299286 PowerSeries

theorem Q_eq : ((1 - X) ^ 4 * (1 + X) * (1 + X ^ 2) : PowerSeries ℤ) =
    1 - C 3 * X^1 + C 3 * X^2 - X^3 - X^4 + C 3 * X^5 - C 3 * X^6 + X^7 := by
  simp only [map_ofNat]
  ring

theorem R_eq : (1 + 8 * X + 14 * X ^ 2 + 17 * X ^ 3 + 14 * X ^ 4 + 8 * X ^ 5 + X ^ 6 :
    PowerSeries ℤ) = 1 + C 8 * X^1 + C 14 * X^2 + C 17 * X^3 + C 14 * X^4 + C 8 * X^5 + X^6 := by
  simp only [map_ofNat]
  ring

theorem thm : type_of% @OMA.S_oeis_a299286.main := by
  rw [Q_eq, R_eq]
  ext k
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, mul_left_comm (mk a) (C _),
    coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_X_pow, coeff_C, coeff_one]
  rcases Nat.lt_or_ge k 7 with h | h
  · interval_cases k <;> simp [a]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 7 := ⟨k - 7, by omega⟩
    have hr : a (j + 7) = 3 * a (j + 6) - 3 * a (j + 5) + a (j + 4) + a (j + 3) -
      3 * a (j + 2) + 3 * a (j + 1) - a (j + 0) := rfl
    simp only [show 1 ≤ j + 7 by omega, show 2 ≤ j + 7 by omega, show 3 ≤ j + 7 by omega,
      show 4 ≤ j + 7 by omega, show 5 ≤ j + 7 by omega, show 6 ≤ j + 7 by omega,
      show 7 ≤ j + 7 by omega, if_true, show j + 7 ≠ 0 by omega, show j + 7 ≠ 1 by omega,
      show j + 7 ≠ 2 by omega, show j + 7 ≠ 3 by omega, show j + 7 ≠ 4 by omega,
      show j + 7 ≠ 5 by omega, show j + 7 ≠ 6 by omega, if_false,
      show j + 7 - 1 = j + 6 by omega, show j + 7 - 2 = j + 5 by omega,
      show j + 7 - 3 = j + 4 by omega, show j + 7 - 4 = j + 3 by omega,
      show j + 7 - 5 = j + 2 by omega, show j + 7 - 6 = j + 1 by omega,
      show j + 7 - 7 = j by omega, show j + 1 ≠ 0 by omega, show j + 2 ≠ 0 by omega,
      show j + 3 ≠ 0 by omega, show j + 4 ≠ 0 by omega, show j + 5 ≠ 0 by omega,
      show j + 6 ≠ 0 by omega, add_zero] at hr ⊢
    linarith

end OMA.A299286proof

theorem OMA.solution : type_of% @OMA.S_oeis_a299286.main := OMA.A299286proof.thm
