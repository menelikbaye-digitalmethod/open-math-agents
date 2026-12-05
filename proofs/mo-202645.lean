import OMAStatements.S_mo_202645
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_202645.main := by
  intro x hx
  have hq : (x : ℚ) ≠ 0 := by exact_mod_cast hx
  rw [padicNorm.eq_zpow_of_nonzero hq, padicValRat.of_int]
  set v := padicValInt 2 x
  have hdvd : (2 : ℤ) ^ v ∣ x := by exact_mod_cast padicValInt_dvd (p := 2) x
  have hle : (2 : ℤ) ^ v ≤ |x| := Int.le_of_dvd (abs_pos.mpr hx) ((dvd_abs _ _).mpr hdvd)
  have hle' : ((2 : ℚ) ^ v) ≤ |(x : ℚ)| := by exact_mod_cast hle
  have hpos : (0 : ℚ) < (2 : ℚ) ^ (-(v : ℤ)) := by positivity
  rw [not_lt]
  calc (1 : ℚ) = (2 : ℚ) ^ v * (2 : ℚ) ^ (-(v : ℤ)) := by
        rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
    _ ≤ |(x : ℚ)| * (2 : ℚ) ^ (-(v : ℤ)) := mul_le_mul_of_nonneg_right hle' hpos.le
    _ = |(x : ℚ)| * ((2 : ℕ) : ℚ) ^ (-(v : ℤ)) := by norm_num
