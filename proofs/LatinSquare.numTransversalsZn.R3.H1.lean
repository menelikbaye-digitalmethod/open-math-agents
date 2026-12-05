import OMAReductions.R_LatinSquare_numTransversalsZn_R3
import Mathlib

-- Step LatinSquare.numTransversalsZn.R3.H1: hypothesis H1 of reduction LatinSquare.numTransversalsZn.R3
-- Credit: @muhuuh
-- Take c₁ = 1/a and c₂ = b/(b+1): n! ≤ aⁿ z gives (1/a)ⁿ n! ≤ z, (b+1)ⁿ z ≤ bⁿ n! gives z ≤ (b/(b+1))ⁿ n!,
-- and 1/a < b/(b+1) since b + 1 < 3b ≤ ab.

theorem OMA.solution : OMA.R_LatinSquare_numTransversalsZn_R3.H1 := by
  rintro ⟨a, b, ha, hb, h⟩
  have haR : (3 : ℝ) ≤ a := by exact_mod_cast ha
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hapos : (0 : ℝ) < a := by linarith
  have hb1 : (0 : ℝ) < (b : ℝ) + 1 := by linarith
  refine ⟨1 / (a : ℝ), one_div_pos.mpr hapos, (b : ℝ) / ((b : ℝ) + 1), ?_, ?_, ?_⟩
  · rw [div_lt_one hb1]
    linarith
  · rw [div_lt_div_iff₀ hapos hb1]
    nlinarith [mul_le_mul_of_nonneg_left haR (by linarith : (0 : ℝ) ≤ b)]
  · intro n hn hodd
    obtain ⟨h1, h2⟩ := h n hn hodd
    have h1R : (n.factorial : ℝ) ≤ (a : ℝ) ^ n * (LatinSquare.z n : ℝ) := by exact_mod_cast h1
    have h2R : ((b : ℝ) + 1) ^ n * (LatinSquare.z n : ℝ) ≤ (b : ℝ) ^ n * (n.factorial : ℝ) := by
      exact_mod_cast h2
    have han : (0 : ℝ) < (a : ℝ) ^ n := pow_pos hapos n
    have hbn : (0 : ℝ) < ((b : ℝ) + 1) ^ n := pow_pos hb1 n
    constructor
    · rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, div_le_iff₀ han]
      linarith
    · rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hbn]
      linarith
