import OMAStatements.S_mo_260279
import Mathlib

namespace OMA.W285

open OMA.S_mo_260279 PowerSeries

theorem coef_zero_of {m : ℕ} (h : ¬ 4 ∣ m) : coef m = 0 := by
  simp [coef, h]

theorem prod_ne (n : ℕ) : ∏ k ∈ Finset.Icc 1 n, ((4 * (k : ℚ) - 1) * (4 * k)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro k hk
  have hk1 : (1 : ℚ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  apply mul_ne_zero <;> linarith

theorem coef_rec (n : ℕ) :
    coef (4 * (n + 1)) * ((4 * (n : ℚ) + 4) * (4 * n + 3)) = -coef (4 * n) := by
  unfold coef
  have h1 : 4 ∣ 4 * (n + 1) := Nat.dvd_mul_right 4 _
  have h2 : 4 ∣ 4 * n := Nat.dvd_mul_right 4 _
  rw [if_pos h1, if_pos h2, Nat.mul_div_cancel_left _ (by norm_num),
    Nat.mul_div_cancel_left _ (by norm_num), Finset.prod_Icc_succ_top (by omega)]
  have hP := prod_ne n
  have hq : ((4 * ((n + 1 : ℕ) : ℚ) - 1) * (4 * ((n + 1 : ℕ) : ℚ))) = (4 * (n : ℚ) + 4) * (4 * n + 3) := by
    push_cast
    ring
  rw [hq]
  generalize ∏ k ∈ Finset.Icc 1 n, ((4 * (k : ℚ) - 1) * (4 * k)) = P at hP ⊢
  have ha : (4 * (n : ℚ) + 4) * (4 * n + 3) ≠ 0 := by positivity
  field_simp
  ring

theorem coeff_z (m : ℕ) : coeff m z = coef m := by
  simp [z]

theorem part1 : d⁄dX ℚ (d⁄dX ℚ z) = -(X ^ 2 * z) := by
  ext m
  rw [coeff_derivative, coeff_derivative, map_neg, coeff_X_pow_mul', coeff_z]
  by_cases hd : 4 ∣ m + 1 + 1
  · obtain ⟨j, hj⟩ := hd
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    have hm : m = 4 * n + 2 := by omega
    subst hm
    rw [if_pos (by omega), coeff_z, show 4 * n + 2 - 2 = 4 * n by omega, ← coef_rec n,
      show 4 * n + 2 + 1 + 1 = 4 * (n + 1) by ring]
    push_cast
    ring
  · rw [coef_zero_of hd, zero_mul, zero_mul]
    split_ifs with h2
    · rw [coeff_z, coef_zero_of (by omega), neg_zero]
    · rw [neg_zero]

theorem const_z : constantCoeff z ≠ 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_z]
  simp [coef]

end OMA.W285

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_260279.main := by
  have h1 := OMA.W285.part1
  have hinv := PowerSeries.mul_inv_cancel _ OMA.W285.const_z
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_inv', map_neg, h1]
    linear_combination (X ^ 2 : PowerSeries ℚ) * hinv
  · rw [OMA.W285.coeff_z]
    simp [OMA.S_mo_260279.coef]
    norm_num
  · rw [OMA.W285.coeff_z]
    simp [OMA.S_mo_260279.coef, show Finset.Icc 1 2 = {1, 2} by decide]
    norm_num
  · rw [OMA.W285.coeff_z]
    simp [OMA.S_mo_260279.coef, show Finset.Icc 1 3 = {1, 2, 3} by decide]
    norm_num
