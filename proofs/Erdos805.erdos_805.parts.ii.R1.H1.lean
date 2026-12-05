import OMAReductions.R_Erdos805_erdos_805_parts_ii_R1

theorem OMA.solution : OMA.R_Erdos805_erdos_805_parts_ii_R1.H1 := by
  rintro ⟨N₀, hN⟩
  unfold Erdos805.HasRamseyGraphs
  filter_upwards [Filter.eventually_ge_atTop (max N₀ 1)] with n hn
  have hn1 : (1 : ℕ) ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnpos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le one_pos hn1R
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1R
  have hcube0 : 0 ≤ Real.log (n : ℝ) ^ 3 := pow_nonneg hlog0 3
  have hceil : (⌈Real.log (n : ℝ)⌉₊ : ℝ) < Real.log (n : ℝ) + 1 := Nat.ceil_lt_add_one hlog0
  have h1 : (⌈Real.log (n : ℝ)⌉₊ : ℝ) - 1 < Real.log (n : ℝ) := by linarith
  have hA : Real.exp ((⌈Real.log (n : ℝ)⌉₊ : ℝ) - 1) < (n : ℝ) := by
    calc Real.exp ((⌈Real.log (n : ℝ)⌉₊ : ℝ) - 1) < Real.exp (Real.log (n : ℝ)) :=
          Real.exp_lt_exp.mpr h1
      _ = (n : ℝ) := Real.exp_log hnpos
  have hB : (n : ℝ) ≤ Real.exp (⌈Real.log (n : ℝ)⌉₊ : ℝ) := by
    calc (n : ℝ) = Real.exp (Real.log (n : ℝ)) := (Real.exp_log hnpos).symm
      _ ≤ Real.exp (⌈Real.log (n : ℝ)⌉₊ : ℝ) := Real.exp_le_exp.mpr (Nat.le_ceil _)
  obtain ⟨G, hG⟩ := hN n hnN ⌊Real.log (n : ℝ) ^ 3⌋₊ ⌈Real.log (n : ℝ)⌉₊
    (Nat.floor_le hcube0) (Nat.lt_floor_add_one _) hA hB
  refine ⟨G, ?_⟩
  intro S hS
  obtain ⟨⟨C, hCS, hC⟩, ⟨I, hIS, hI⟩⟩ := hG S hS
  refine ⟨⟨C, hCS, hC.card_eq.ge, hC.isClique⟩, ⟨I, hIS, hI.card_eq.ge, ?_⟩⟩
  have hIc := hI.isClique
  rwa [SimpleGraph.isClique_compl] at hIc
