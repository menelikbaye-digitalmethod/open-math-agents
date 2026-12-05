import OMAReductions.R_Green50_green_50_R1
import Mathlib

open scoped Pointwise

theorem OMA.solution : OMA.R_Green50_green_50_R1.H1 := by
  rintro ⟨C, hC, hcore⟩
  refine ⟨(C : ℝ), by exact_mod_cast hC, ?_⟩
  intro n A hA
  obtain ⟨W, v, hsub, hineq⟩ := hcore n A hA
  refine ⟨W, v, hsub, ?_⟩
  set d := Module.finrank (ZMod 2) W
  have hcardF : Fintype.card (𝔽₂ n) = 2 ^ n := by simp
  have hc0 : 0 < A.card := Finset.card_pos.mpr hA
  have hα : ((A.dens : ℚ≥0) : ℝ) = (A.card : ℝ) / 2 ^ n := by
    rw [Finset.dens, hcardF]; push_cast; ring
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcR : (0 : ℝ) < A.card := by exact_mod_cast hc0
  have hR : (2 : ℝ) ^ n * (A.card : ℝ) ^ C ≤ (2 : ℝ) ^ (d + C * n) := by exact_mod_cast hineq
  have hlog := Real.log_le_log (by positivity) hR
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  have hx : Real.log (1 / ((A.dens : ℚ≥0) : ℝ)) = n * Real.log 2 - Real.log A.card := by
    rw [hα, one_div_div, Real.log_div (by positivity) (by positivity), Real.log_pow]
  show (n : ℝ) - (C : ℝ) * Real.logb 2 (1 / ((A.dens : ℚ≥0) : ℝ)) ≤ (d : ℝ)
  rw [Real.logb, hx]
  have key : (C : ℝ) * Real.log A.card ≤ ((d : ℝ) + C * n - n) * Real.log 2 := by nlinarith
  have key2 : (C : ℝ) * Real.log A.card / Real.log 2 ≤ (d : ℝ) + C * n - n := by
    rw [div_le_iff₀ hL]; exact key
  have e : (C : ℝ) * ((n * Real.log 2 - Real.log A.card) / Real.log 2) =
      C * n - C * Real.log A.card / Real.log 2 := by
    field_simp
  rw [e]; linarith
