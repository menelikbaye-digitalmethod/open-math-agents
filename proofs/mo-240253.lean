import OMAStatements.S_mo_240253
import Mathlib

/-!
# MO 240253: `G_2(x) = 1/(1-x^2) + 1/(1-x^3) - 1/(1-x^6)`

For `m ≥ 1`, `(1 - X^m)⁻¹ = ∑_{m ∣ t} X^t`: the product `(∑_{m ∣ t} X^t) (1 - X^m)` has coefficient
`[m ∣ n] - [m ≤ n][m ∣ n - m] = [n = 0]`. The identity then holds coefficientwise by
inclusion-exclusion, `[2 ∣ t ∨ 3 ∣ t] = [2 ∣ t] + [3 ∣ t] - [6 ∣ t]`.
-/

namespace OMA.P240253

open PowerSeries

/-- The indicator series `∑_{m ∣ t} X^t`. -/
noncomputable def ind (m : ℕ) : PowerSeries ℚ := mk fun t => if m ∣ t then 1 else 0

lemma ind_mul (m : ℕ) (hm : 0 < m) : ind m * (1 - X ^ m) = 1 := by
  have hm0 : m ≠ 0 := by omega
  ext n
  simp only [ind, mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_mk, coeff_one]
  by_cases h0 : n = 0
  · subst h0; simp [hm0]
  · by_cases hmn : m ≤ n
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
      simp [hm0]
    · have hnd : ¬ m ∣ n := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h0) (by omega)
      simp [hnd, hmn, h0]

lemma inv_eq (m : ℕ) (hm : 0 < m) : (1 - X ^ m : PowerSeries ℚ)⁻¹ = ind m := by
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one]
  · exact ind_mul m hm
  · simp [show m ≠ 0 by omega]

theorem main' :
    (PowerSeries.mk fun t : ℕ => if 2 ∣ t ∨ 3 ∣ t then (1 : ℚ) else 0) =
      (1 - PowerSeries.X ^ 2 : PowerSeries ℚ)⁻¹ + (1 - PowerSeries.X ^ 3 : PowerSeries ℚ)⁻¹
        - (1 - PowerSeries.X ^ 6 : PowerSeries ℚ)⁻¹ := by
  rw [inv_eq 2 (by norm_num), inv_eq 3 (by norm_num), inv_eq 6 (by norm_num)]
  ext n
  have h6 : 6 ∣ n ↔ 2 ∣ n ∧ 3 ∣ n := by omega
  simp only [ind, map_add, map_sub, coeff_mk]
  by_cases h2 : 2 ∣ n <;> by_cases h3 : 3 ∣ n <;> simp [h2, h3, h6]

end OMA.P240253

theorem OMA.solution : type_of% @OMA.S_mo_240253.main := OMA.P240253.main'
