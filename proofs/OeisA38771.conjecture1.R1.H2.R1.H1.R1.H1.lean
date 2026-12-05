import OMAReductions.R_OeisA38771_conjecture1_R1_H2_R1_H1_R1

-- Step OeisA38771.conjecture1.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction OeisA38771.conjecture1.R1.H2.R1.H1.R1
-- Credit: @brunopjacob
-- H1 := 

theorem OMA.solution : OMA.R_OeisA38771_conjecture1_R1_H2_R1_H1_R1.H1 := by
  intro h ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk0 : (0 : ℝ) < k := lt_trans (one_div_pos.mpr hε) hk
  have hk1 : 1 ≤ k := by
    have : 0 < k := by exact_mod_cast hk0
    omega
  have hkε : 1 < (k : ℝ) * ε := by rwa [div_lt_iff₀ hε] at hk
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨n, hn, q, r, hprop, hle⟩ := h k N hk1
  refine ⟨n, hn, q, r, hprop, ?_⟩
  have hle' : (k : ℝ) * ((q : ℝ) * r) ≤ ((k : ℝ) + 1) * (Nat.nth Nat.Prime n : ℝ) ^ 2 := by
    exact_mod_cast hle
  have hP : (0 : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) ^ 2 := by positivity
  have key : (k : ℝ) * ((q : ℝ) * r) ≤ k * ((1 + ε) * (Nat.nth Nat.Prime n : ℝ) ^ 2) := by
    calc (k : ℝ) * ((q : ℝ) * r) ≤ ((k : ℝ) + 1) * (Nat.nth Nat.Prime n : ℝ) ^ 2 := hle'
      _ ≤ ((k : ℝ) + k * ε) * (Nat.nth Nat.Prime n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) hP
      _ = k * ((1 + ε) * (Nat.nth Nat.Prime n : ℝ) ^ 2) := by ring
  exact le_of_mul_le_mul_left key hk0
