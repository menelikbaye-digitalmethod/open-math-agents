import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H2_R2.H3 := by
  intro k N s hk hs h
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hcast : (((2 * k - 1 : ℕ)) : ℝ) = 2 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]
    push_cast <;> ring
  have h' : (((2 * k * s : ℕ)) : ℝ) ≤ (((2 * k - 1) * N : ℕ) : ℝ) := by
    exact_mod_cast h
  have hR : 2 * (k : ℝ) * (s : ℝ) ≤ (2 * (k : ℝ) - 1) * (N : ℝ) := by
    first
    | (rw [← hcast]; exact_mod_cast h)
    | (simp only [Nat.cast_mul, hcast] at h'
       push_cast at h'
       linarith)
  have hsN : s < N := by
    by_contra hc
    push_neg at hc
    have hcR : (N : ℝ) ≤ (s : ℝ) := by exact_mod_cast hc
    nlinarith [mul_le_mul_of_nonneg_left hcR (by linarith : (0 : ℝ) ≤ 2 * (k : ℝ) - 1)]
  have hNR : (s : ℝ) < (N : ℝ) := by exact_mod_cast hsN
  have hN : (0 : ℝ) < (N : ℝ) := by linarith
  refine ⟨hsN, ?_, ?_⟩
  · rw [one_sub_div hN.ne', div_le_div_iff₀ (by positivity) hN]
    nlinarith
  · apply Real.log_pos
    rw [one_lt_div hsR]
    exact hNR
