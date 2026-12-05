import OMAStatements.S_oeis_a261955
import Mathlib

namespace OMA.S_oeis_a261955
open PowerSeries

lemma a_step (m : ℕ) : a (m + 6) = a (m + 4) + inc (m + 6) := rfl

lemma rec14 (m : ℕ) : a (m + 14) = a (m + 12) + a (m + 6) - a (m + 4) := by
  have h1 := a_step (m + 8)
  have h2 := a_step m
  have h3 : inc (m + 8 + 6) = inc (m + 6) := by
    unfold inc
    have : (m + 8 + 6) % 8 = (m + 6) % 8 := by omega
    rw [this]
  have e1 : m + 8 + 6 = m + 14 := by ring
  have e2 : m + 8 + 4 = m + 12 := by ring
  rw [e1, e2] at h1
  rw [e1] at h3
  linarith

end OMA.S_oeis_a261955

theorem OMA.solution : type_of% @OMA.S_oeis_a261955.main := by
  open OMA.S_oeis_a261955 PowerSeries in
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 14 := ⟨n - 14, by omega⟩
    have := rec14 m
    have e1 : m + 14 - 2 = m + 12 := by omega
    have e2 : m + 14 - 8 = m + 6 := by omega
    have e3 : m + 14 - 10 = m + 4 := by omega
    rw [e1, e2, e3]
    exact this
  · have hP : ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1) * (X ^ 4 + 1) : PowerSeries ℤ) = X^10 - X^8 - X^2 + 1 := by ring
    rw [hP]
    have hR : (-(3 * X ^ 13 + 9 * X ^ 12 - 15 * X ^ 11 - 13 * X ^ 10 - 9 * X ^ 9 - 5 * X ^ 8 - 9 * X ^ 7 -
        3 * X ^ 6 - 9 * X ^ 5 - 6 * X ^ 4 - 12 * X ^ 3 - 5 * X ^ 2 - 3 * X - 1) : PowerSeries ℤ) = -(C (3:ℤ) * X ^ 13 + C 9 * X ^ 12 - C 15 * X ^ 11 - C 13 * X ^ 10 - C 9 * X ^ 9 - C 5 * X ^ 8 - C 9 * X ^ 7 - C 3 * X ^ 6 - C 9 * X ^ 5 - C 6 * X ^ 4 - C 12 * X ^ 3 - C 5 * X ^ 2 - C 3 * X ^ 1 - C 1 * X ^ 0) := by
      simp only [map_ofNat, map_one, pow_one, pow_zero, mul_one]
    rw [hR]
    ext n
    conv_rhs => simp only [map_neg, map_sub, map_add, coeff_C_mul_X_pow]
    simp only [coeff_X_pow, mul_add, mul_sub, mul_one, map_add, map_sub, map_neg, coeff_mk, coeff_mul_X_pow', coeff_X_pow]
    by_cases hn : 14 ≤ n
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 14 := ⟨n - 14, by omega⟩
      have := OMA.S_oeis_a261955.rec14 m
      have e1 : m + 14 - 2 = m + 12 := by omega
      have e2 : m + 14 - 8 = m + 6 := by omega
      have e3 : m + 14 - 10 = m + 4 := by omega
      simp [e1, e2, e3]
      omega
    · interval_cases n <;> simp [OMA.S_oeis_a261955.a, OMA.S_oeis_a261955.inc]
