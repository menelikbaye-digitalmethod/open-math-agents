import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H1_R2.H3 := by
  intro k N s hk hs h
  have hk1 : 1 ≤ 2 * k := by omega
  have hR : (2 * (k : ℝ)) * (s : ℝ) ≤ (2 * (k : ℝ) - 1) * (N : ℝ) := by
    have h' := (Nat.cast_le (α := ℝ)).mpr h
    push_cast [Nat.cast_sub hk1] at h'
    linarith
  have hs' : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hk' : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk2 : (0 : ℝ) < 2 * (k : ℝ) := by linarith
  have hsNR : (s : ℝ) < (N : ℝ) := by
    by_contra hc
    push_neg at hc
    have hm : (2 * (k : ℝ) - 1) * (N : ℝ) ≤ (2 * (k : ℝ) - 1) * (s : ℝ) :=
      mul_le_mul_of_nonneg_left hc (by linarith)
    nlinarith
  have hsN : s < N := by exact_mod_cast hsNR
  have hN : (0 : ℝ) < (N : ℝ) := by linarith
  refine ⟨hsN, ?_, ?_⟩
  · have e : (s : ℝ) / (N : ℝ) ≤ (2 * (k : ℝ) - 1) / (2 * (k : ℝ)) := by
      rw [div_le_div_iff₀ hN hk2]
      linarith
    have e2 : (2 * (k : ℝ) - 1) / (2 * (k : ℝ)) = 1 - 1 / (2 * (k : ℝ)) := by
      rw [sub_div, div_self (ne_of_gt hk2)]
    linarith
  · exact Real.log_pos ((one_lt_div hs').mpr hsNR)
