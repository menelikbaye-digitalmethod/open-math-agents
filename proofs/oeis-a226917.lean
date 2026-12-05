import OMAStatements.S_oeis_a226917
import Mathlib

namespace OMA.A226917proof
open OMA.S_oeis_a226917 PowerSeries

theorem Q_eq : ((2 * X - 1) ^ 2 * (2 * X ^ 2 - 1) : PowerSeries ℤ) =
    C 4 * X^1 - 1 - C 2 * X^2 - C 8 * X^3 + C 8 * X^4 := by
  simp only [map_ofNat]
  ring

theorem R_eq : (-(X ^ 2 * (5 * X ^ 3 - 5 * X ^ 2 + 1)) : PowerSeries ℤ) =
    C 5 * X^4 - X^2 - C 5 * X^5 := by
  simp only [map_ofNat]
  ring

theorem thm : type_of% @OMA.S_oeis_a226917.main := by
  rw [Q_eq, R_eq]
  ext k
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, mul_left_comm (mk a) (C _),
    coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_X_pow, coeff_C]
  rcases Nat.lt_or_ge k 6 with h | h
  · interval_cases k <;> simp [a]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 6 := ⟨k - 6, by omega⟩
    have hr : a (j + 6) = 4 * a (j + 5) - 2 * a (j + 4) - 8 * a (j + 3) + 8 * a (j + 2) := rfl
    simp only [show 1 ≤ j + 6 by omega, show 2 ≤ j + 6 by omega, show 3 ≤ j + 6 by omega,
      show 4 ≤ j + 6 by omega, if_true, show j + 6 ≠ 0 by omega, show j + 6 ≠ 2 by omega,
      show j + 6 ≠ 4 by omega, show j + 6 ≠ 5 by omega, if_false,
      show j + 6 - 1 = j + 5 by omega, show j + 6 - 2 = j + 4 by omega,
      show j + 6 - 3 = j + 3 by omega, show j + 6 - 4 = j + 2 by omega, show j + 6 - 5 = j + 1 by omega,
      show 5 ≤ j + 6 by omega, show j + 2 ≠ 0 by omega, show j + 1 ≠ 0 by omega]
    linarith

end OMA.A226917proof

theorem OMA.solution : type_of% @OMA.S_oeis_a226917.main := OMA.A226917proof.thm
