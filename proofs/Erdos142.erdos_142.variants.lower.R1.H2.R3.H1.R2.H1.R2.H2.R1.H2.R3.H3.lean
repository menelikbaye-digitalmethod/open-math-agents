import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H2_R3

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H2_R3.H3 := by
  intro k hk C c ε hC hc hε
  let M : ℝ := 2 * (k : ℝ) * C
  have hM_pos : 0 < M := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    positivity
  let L : ℝ := max 0 (Real.log M) / (c / 2)
  have hL_nonneg : 0 ≤ L := div_nonneg (le_max_left _ _) (by linarith)
  let N₀ : ℕ := max 3 (Nat.ceil (Real.exp (L ^ (1 / ε))))
  refine ⟨N₀, c / 2, by linarith, ?_⟩
  intro N p hN hNp hple
  have hN3 : 3 ≤ N := le_trans (le_max_left _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hlogN_pos : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hlog_le : Real.log (N : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_le_log hN_pos (by exact_mod_cast hNp)
  have hrpow_le : Real.log (N : ℝ) ^ ε ≤ Real.log (p : ℝ) ^ ε :=
    Real.rpow_le_rpow hlogN_pos hlog_le hε.le
  have hexp_p_le : Real.exp (-c * Real.log (p : ℝ) ^ ε) ≤ Real.exp (-c * Real.log (N : ℝ) ^ ε) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hN_ge_exp : Real.exp (L ^ (1 / ε)) ≤ (N : ℝ) := by
    have h1 : Nat.ceil (Real.exp (L ^ (1 / ε))) ≤ N := le_trans (le_max_right _ _) hN
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hL_le_log : L ^ (1 / ε) ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp (L ^ (1 / ε))]
    exact Real.log_le_log (Real.exp_pos _) hN_ge_exp
  have hL_le_pow : L ≤ Real.log (N : ℝ) ^ ε := by
    have h1 : (L ^ (1 / ε)) ^ ε ≤ Real.log (N : ℝ) ^ ε :=
      Real.rpow_le_rpow (Real.rpow_nonneg hL_nonneg _) hL_le_log hε.le
    rw [← Real.rpow_mul hL_nonneg, one_div_mul_cancel hε.ne', Real.rpow_one] at h1
    exact h1
  have hlogM_le : Real.log M ≤ (c / 2) * Real.log (N : ℝ) ^ ε := by
    have h1 : max 0 (Real.log M) ≤ (c / 2) * Real.log (N : ℝ) ^ ε := by
      have hc2 : 0 < c / 2 := by linarith
      have := (div_le_iff₀ hc2).mp hL_le_pow
      linarith
    exact le_trans (le_max_right _ _) h1
  have hM_le_exp : M ≤ Real.exp ((c / 2) * Real.log (N : ℝ) ^ ε) := by
    rw [← Real.exp_log hM_pos]
    exact Real.exp_le_exp.mpr hlogM_le
  have hM_prod : M * Real.exp (-(c / 2) * Real.log (N : ℝ) ^ ε) ≤ 1 := by
    calc
      M * Real.exp (-(c / 2) * Real.log (N : ℝ) ^ ε)
          ≤ Real.exp ((c / 2) * Real.log (N : ℝ) ^ ε) *
              Real.exp (-(c / 2) * Real.log (N : ℝ) ^ ε) :=
            mul_le_mul_of_nonneg_right hM_le_exp (Real.exp_pos _).le
      _ = Real.exp (((c / 2) * Real.log (N : ℝ) ^ ε) + (-(c / 2) * Real.log (N : ℝ) ^ ε)) :=
            (Real.exp_add _ _).symm
      _ = 1 := by simp
  have hp_real : (p : ℝ) ≤ 2 * (k : ℝ) * (N : ℝ) := by exact_mod_cast hple
  have hCp : C * (p : ℝ) ≤ M * (N : ℝ) := by
    calc
      C * (p : ℝ) ≤ C * (2 * (k : ℝ) * (N : ℝ)) := mul_le_mul_of_nonneg_left hp_real hC.le
      _ = M * (N : ℝ) := by dsimp [M]; ring
  have hexp_comb :
      Real.exp (-c * Real.log (N : ℝ) ^ ε) * Real.exp ((c / 2) * Real.log (N : ℝ) ^ ε) =
        Real.exp (-(c / 2) * Real.log (N : ℝ) ^ ε) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) * Real.exp ((c / 2) * Real.log (N : ℝ) ^ ε)
        ≤ M * (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε) *
            Real.exp ((c / 2) * Real.log (N : ℝ) ^ ε) := by
          have h1 : C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) ≤
              M * (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε) :=
            mul_le_mul hCp hexp_p_le (Real.exp_pos _).le (by positivity)
          exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = (N : ℝ) * (M * Real.exp (-(c / 2) * Real.log (N : ℝ) ^ ε)) := by
          rw [mul_assoc (M * (N : ℝ)), hexp_comb]
          ring
    _ ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left hM_prod hN_pos.le
    _ = (N : ℝ) := mul_one _
