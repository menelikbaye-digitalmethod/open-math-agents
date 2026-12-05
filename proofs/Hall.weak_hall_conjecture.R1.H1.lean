import OMAReductions.R_Hall_weak_hall_conjecture_R1
import Mathlib

-- Step Hall.weak_hall_conjecture.R1.H1: hypothesis H1 of reduction Hall.weak_hall_conjecture.R1
-- Credit: @muhuuh
-- Keep C' = min C (1/2). For x ≠ 0 we have |x| ≥ 1, so |x|^(1/2 - ε) ≤ |x|^(1/2) and the bound weakens.
-- For x = 0, y² ≠ 0 forces |y²| ≥ 1, while C' · 0^(1/2 - ε) ≤ C' ≤ 1/2.

theorem OMA.solution : OMA.R_Hall_weak_hall_conjecture_R1.H1 := by
  rintro ⟨C, hC, hI⟩ ε hε
  refine ⟨min C (1 / 2), lt_min hC (by norm_num), ?_⟩
  intro x y hxy
  have hmin : min C (1 / 2) ≤ C := min_le_left _ _
  have hmin2 : min C (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hmin0 : 0 < min C (1 / 2) := lt_min hC (by norm_num)
  by_cases hx : x = 0
  · subst hx
    have hy : y ≠ 0 := by
      rintro rfl
      exact hxy (by ring)
    have h1 : (1 : ℤ) ≤ y ^ 2 := by
      have := Int.one_le_abs hy
      nlinarith [sq_abs y]
    simp only [Int.cast_zero, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, gt_iff_lt]
    have hy2 : (1 : ℝ) ≤ ((|y ^ 2| : ℤ) : ℝ) := by
      exact_mod_cast h1.trans (le_abs_self _)
    have hpow : (0 : ℝ) ^ (2⁻¹ - ε) ≤ 1 := by
      rcases eq_or_ne (2⁻¹ - ε) 0 with h0 | h0
      · rw [h0, Real.rpow_zero]
      · rw [Real.zero_rpow h0]
        norm_num
    have hb : min C (1 / 2) * (0 : ℝ) ^ (2⁻¹ - ε) ≤ 1 / 2 := by
      calc min C (1 / 2) * (0 : ℝ) ^ (2⁻¹ - ε) ≤ min C (1 / 2) * 1 :=
            mul_le_mul_of_nonneg_left hpow hmin0.le
        _ ≤ 1 / 2 := by linarith
    linarith
  · have hx1 : (1 : ℝ) ≤ |(x : ℝ)| := by
      have : (1 : ℤ) ≤ |x| := Int.one_le_abs hx
      exact_mod_cast this
    have hle : |(x : ℝ)| ^ (2⁻¹ - ε) ≤ |(x : ℝ)| ^ (2⁻¹ : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hpos : 0 ≤ |(x : ℝ)| ^ (2⁻¹ - ε) := by positivity
    have h := hI x y hxy
    have : min C (1 / 2) * |(x : ℝ)| ^ (2⁻¹ - ε) ≤ C * |(x : ℝ)| ^ (2⁻¹ : ℝ) :=
      mul_le_mul hmin hle hpos hC.le
    linarith
