import OMAStatements.S_oeis_a208658
import Mathlib

namespace OMA.P_oeis_a208658

open OMA.S_oeis_a208658 PowerSeries

theorem closed (n : ℕ) (hn : 1 ≤ n) : a n = (n : ℤ) * ((2 : ℤ) ^ n - 1) - (2 : ℤ) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := Nat.sum_range_choose (m + 1)
  rw [Finset.sum_range_succ', Nat.choose_zero_right] at h
  have := congrArg (Nat.cast : ℕ → ℤ) h
  simp only [a, Finset.sum_sub_distrib, ← Finset.mul_sum, Nat.add_sub_cancel, ← Nat.cast_sum,
    Nat.sum_range_choose]
  push_cast at this ⊢
  linear_combination (↑m + 1) * this

theorem gf : ((1-X)^2*(1-2*X)^2*F = (4 : PowerSeries ℤ)*X^2 - 7*X^3 + 2*X^4) := by
  have hden : ((1 - X) ^ 2 * (1 - 2 * X) ^ 2 : PowerSeries ℤ) =
      1 - C (6 : ℤ) * X ^ 1 + C (13 : ℤ) * X ^ 2 - C (12 : ℤ) * X ^ 3 + C (4 : ℤ) * X ^ 4 := by
    simp only [map_ofNat]
    ring
  rw [hden, mul_comm, show (4 : PowerSeries ℤ) * X ^ 2 - 7 * X ^ 3 + 2 * X ^ 4 =
      C (4 : ℤ) * X ^ 2 - C (7 : ℤ) * X ^ 3 + C (2 : ℤ) * X ^ 4 by simp only [map_ofNat]]
  ext n
  simp only [F, mul_sub, mul_add, mul_one, map_sub, map_add, mul_left_comm (mk a) (C _),
    coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
  rcases Nat.lt_or_ge n 5 with h | h
  · interval_cases n <;> simp [a, Finset.sum_range_succ, Nat.choose]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    simp only [show 1 ≤ m + 5 by omega, show 2 ≤ m + 5 by omega, show 3 ≤ m + 5 by omega,
      show 4 ≤ m + 5 by omega, Nat.reduceSubDiff, ↓reduceIte, add_eq_zero, OfNat.ofNat_ne_zero,
      one_ne_zero, and_false]
    rw [closed _ (by omega), closed _ (by omega), closed _ (by omega), closed _ (by omega),
      closed _ (by omega)]
    simp only [Nat.add_sub_cancel, Nat.reduceSubDiff]
    push_cast
    ring

end OMA.P_oeis_a208658

theorem OMA.solution : type_of% @OMA.S_oeis_a208658.main :=
  ⟨OMA.P_oeis_a208658.closed, OMA.P_oeis_a208658.gf⟩
