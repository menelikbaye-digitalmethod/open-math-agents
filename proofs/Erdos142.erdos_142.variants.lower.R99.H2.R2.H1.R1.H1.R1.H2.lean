import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H2_R2_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R2_H1_R1_H1_R1.H2 := by
  intro p C u hp hC hrec
  have hM0 : (0 : ℝ) ≤ max (u 0) (2 * C) :=
    le_trans (by linarith) (le_max_right (u 0) (2 * C))
  have h2C : 2 * C ≤ max (u 0) (2 * C) := le_max_right _ _
  have hu0 : u 0 ≤ max (u 0) (2 * C) := le_max_left _ _
  generalize max (u 0) (2 * C) = M at hM0 h2C hu0 ⊢
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with h0 | hj
    · subst h0
      simpa using hu0
    · have hmj : j / 2 < j := Nat.div_lt_self hj (by norm_num)
      have ihm := ih (j / 2) hmj
      have hjm : (j : ℝ) + 1 ≤ 2 * (((j / 2 : ℕ) : ℝ) + 1) := by
        have h1 : j ≤ 2 * (j / 2) + 1 := by omega
        have h2 : (j : ℝ) ≤ 2 * ((j / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
        linarith
      have ha : 0 < ((j : ℝ) + 1) ^ p := Real.rpow_pos_of_pos (by positivity) p
      have hb : 0 < (((j / 2 : ℕ) : ℝ) + 1) ^ p := Real.rpow_pos_of_pos (by positivity) p
      have ht : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
      have h2p : (2 : ℝ) ^ (1 + p) = 2 * (2 : ℝ) ^ p := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      have hab : ((j : ℝ) + 1) ^ p ≤ (2 : ℝ) ^ p * (((j / 2 : ℕ) : ℝ) + 1) ^ p := by
        rw [← Real.mul_rpow (by norm_num) (by positivity)]
        exact Real.rpow_le_rpow (by positivity) hjm hp.le
      have step1 : u (j / 2) / (2 : ℝ) ^ (1 + p) ≤ M / (2 * ((j : ℝ) + 1) ^ p) := by
        rw [h2p]
        calc u (j / 2) / (2 * (2 : ℝ) ^ p)
            ≤ (M / (((j / 2 : ℕ) : ℝ) + 1) ^ p) / (2 * (2 : ℝ) ^ p) :=
              div_le_div_of_nonneg_right ihm (by positivity)
          _ = M / (2 * ((2 : ℝ) ^ p * (((j / 2 : ℕ) : ℝ) + 1) ^ p)) := by
              first | ring | (rw [div_div]; ring)
          _ ≤ M / (2 * ((j : ℝ) + 1) ^ p) :=
              div_le_div_of_nonneg_left hM0 (by positivity) (by linarith)
      have step2 : C / ((j : ℝ) + 1) ^ p ≤ (M / 2) / ((j : ℝ) + 1) ^ p :=
        div_le_div_of_nonneg_right (by linarith) ha.le
      have step3 : M / (2 * ((j : ℝ) + 1) ^ p) + (M / 2) / ((j : ℝ) + 1) ^ p
          = M / ((j : ℝ) + 1) ^ p := by
        first | ring | (rw [div_div]; field_simp; ring) | (rw [div_div]; field_simp)
      calc u j ≤ u (j / 2) / (2 : ℝ) ^ (1 + p) + C / ((j : ℝ) + 1) ^ p := hrec j hj
        _ ≤ M / (2 * ((j : ℝ) + 1) ^ p) + (M / 2) / ((j : ℝ) + 1) ^ p := add_le_add step1 step2
        _ = M / ((j : ℝ) + 1) ^ p := step3
