import OMAReductions.R_Green16_zhao_question_R1

open Finset Real Filter Topology

theorem OMA.solution : OMA.R_Green16_zhao_question_R1.H1 := by
  intro hcore
  let h : ℕ → ℝ := fun N => max 0 (1 / 3 - Real.log (Green16.g N : ℝ) / Real.log (N : ℝ))
  refine ⟨h, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_gt (1 / ε)
    obtain ⟨N₀, hN₀⟩ := hcore j
    refine ⟨max N₀ 2, fun N hN => ?_⟩
    have hN_N0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
    obtain ⟨hg1, hpow⟩ := hN₀ N hN_N0
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hg_pos : (0 : ℝ) < (Green16.g N : ℝ) := by exact_mod_cast hg1
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hpow_r : (N : ℝ) ^ (j + 1) ≤ (Green16.g N : ℝ) ^ (3 * (j + 1)) * (N : ℝ) ^ 3 := by
      exact_mod_cast hpow
    have hlog_le : ((j + 1 : ℕ) : ℝ) * Real.log (N : ℝ) ≤
        ((3 * (j + 1) : ℕ) : ℝ) * Real.log (Green16.g N : ℝ) + 3 * Real.log (N : ℝ) := by
      have h1 := Real.log_le_log (pow_pos hN_pos (j + 1)) hpow_r
      rw [Real.log_pow, Real.log_mul (pow_pos hg_pos _).ne' (pow_pos hN_pos 3).ne',
          Real.log_pow, Real.log_pow] at h1
      simpa using h1
    have hdiv_le : 1 / 3 - Real.log (Green16.g N : ℝ) / Real.log (N : ℝ) ≤ 1 / ((j + 1 : ℕ) : ℝ) := by
      have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      have h3j_pos : (0 : ℝ) < 3 * ((j + 1 : ℕ) : ℝ) * Real.log (N : ℝ) := by positivity
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
      rw [le_div_iff₀ hlogN_pos]
      have h1 : (1 / 3 - 1 / ((j + 1 : ℕ) : ℝ)) * Real.log (N : ℝ) * (3 * ((j + 1 : ℕ) : ℝ)) =
          (((j + 1 : ℕ) : ℝ) - 3) * Real.log (N : ℝ) := by
        field_simp
      have h2 : (((j + 1 : ℕ) : ℝ) - 3) * Real.log (N : ℝ) ≤
          3 * ((j + 1 : ℕ) : ℝ) * Real.log (Green16.g N : ℝ) := by
        push_cast at hlog_le ⊢
        linarith
      nlinarith
    have hj_lt : 1 / ((j + 1 : ℕ) : ℝ) < ε := by
      have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      rw [div_lt_iff₀ hj_pos]
      have h1 : 1 < ε * (j : ℝ) := by
        have := (div_lt_iff₀ hε).mp hj
        linarith
      push_cast
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_left _ _)]
    exact max_lt hε (lt_of_le_of_lt hdiv_le hj_lt)
  · obtain ⟨N₀, hN₀⟩ := hcore 0
    filter_upwards [eventually_ge_atTop (max N₀ 2)] with N hN
    have hN_N0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
    have hg1 : 1 ≤ Green16.g N := (hN₀ N hN_N0).1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hg_pos : (0 : ℝ) < (Green16.g N : ℝ) := by exact_mod_cast hg1
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hexp : 1 / 3 - h N ≤ Real.log (Green16.g N : ℝ) / Real.log (N : ℝ) := by
      have : 1 / 3 - Real.log (Green16.g N : ℝ) / Real.log (N : ℝ) ≤ h N := le_max_right _ _
      linarith
    calc (N : ℝ) ^ (1 / 3 - h N)
        ≤ (N : ℝ) ^ (Real.log (Green16.g N : ℝ) / Real.log (N : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hN_ge1 hexp
      _ = Real.exp (Real.log (N : ℝ) * (Real.log (Green16.g N : ℝ) / Real.log (N : ℝ))) :=
          Real.rpow_def_of_pos hN_pos _
      _ = Real.exp (Real.log (Green16.g N : ℝ)) := by
          rw [mul_div_cancel₀ _ hlogN_pos.ne']
      _ = (Green16.g N : ℝ) := Real.exp_log hg_pos
