import OMAReductions.R_LennonPittel_lennon_pittel_conjecture_R2_H2_R1_H2_R1

-- Step LennonPittel.lennon_pittel_conjecture.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction LennonPittel.lennon_pittel_conjecture.R2.H2.R1.H2.R1
-- Credit: @brunopjacob
-- H1 := 

theorem OMA.solution : OMA.R_LennonPittel_lennon_pittel_conjecture_R2_H2_R1_H2_R1.H1 := by
  rintro ⟨K, hK⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(K : ℝ) / (Real.log 2) ^ 2, fun n => (hK n).trans ?_⟩
  have h : (2 : ℝ) ^ (Nat.log 2 (n + 2)) ≤ ((n : ℝ) + 2) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n + 2 ≠ 0)
  have hlog := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at hlog
  have hL0 : (0 : ℝ) ≤ (Nat.log 2 (n + 2) : ℝ) := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ (n : ℝ) + 2 := by positivity
  have hle : ((n : ℝ) + 2) * (Nat.log 2 (n + 2) : ℝ) * Real.log 2 ≤
      ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hlog hn0
  have hsq : (((n : ℝ) + 2) * (Nat.log 2 (n + 2) : ℝ) * Real.log 2) ^ 2 ≤
      (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (mul_nonneg hn0 hL0) hl2.le) hle 2
  have hcast : (((n + 2) * Nat.log 2 (n + 2) : ℕ) : ℝ) =
      ((n : ℝ) + 2) * (Nat.log 2 (n + 2) : ℝ) := by norm_num
  rw [hcast, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hl2 2)]
  calc (K : ℝ) * (((n : ℝ) + 2) * (Nat.log 2 (n + 2) : ℝ)) ^ 2 * Real.log 2 ^ 2
      = K * (((n : ℝ) + 2) * (Nat.log 2 (n + 2) : ℝ) * Real.log 2) ^ 2 := by ring
    _ ≤ K * (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
