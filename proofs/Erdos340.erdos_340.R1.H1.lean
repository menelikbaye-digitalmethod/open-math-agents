import OMAReductions.R_Erdos340_erdos_340_R1

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos340_erdos_340_R1.H1 := by
  intro h ε hε
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / (2 * ε))
  have hε_gt : (1 : ℝ) / (2 * j + 2 : ℕ) < ε := by
    have hpos : (0 : ℝ) < (2 * j + 2 : ℕ) := by positivity
    rw [div_lt_iff₀ hpos]
    have h1 : 1 < 2 * ε * (j : ℝ) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp hj
      linarith
    push_cast
    linarith
  obtain ⟨C, N₀, hC1, hbound⟩ := h j
  rw [Asymptotics.isBigO_iff]
  refine ⟨(C : ℝ), ?_⟩
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
  have hnN : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  set c := (Set.range Finset.greedySidon ∩ Set.Icc 1 n).ncard
  have hbn : (n : ℝ) ^ j ≤ (C : ℝ) * (c : ℝ) ^ (2 * j + 2) := by
    exact_mod_cast hbound n hnN
  have hC_ge1 : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC1
  have hC_pow : (C : ℝ) ≤ (C : ℝ) ^ (2 * j + 2) := by
    calc (C : ℝ) = (C : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (C : ℝ) ^ (2 * j + 2) := pow_le_pow_right₀ hC_ge1 (by omega)
  have hpow : (n : ℝ) ^ j ≤ ((C : ℝ) * (c : ℝ)) ^ (2 * j + 2) := by
    rw [mul_pow]
    exact hbn.trans (mul_le_mul_of_nonneg_right hC_pow (by positivity))
  have hroot : (n : ℝ) ^ ((j : ℝ) / (2 * j + 2 : ℕ)) ≤ (C : ℝ) * (c : ℝ) := by
    have hpos : (0 : ℝ) < (2 * j + 2 : ℕ) := by positivity
    have h1 : ((n : ℝ) ^ ((j : ℝ) / (2 * j + 2 : ℕ))) ^ (2 * j + 2) = (n : ℝ) ^ j := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, div_mul_cancel₀ _ hpos.ne',
          Real.rpow_natCast]
    have hnonneg : 0 ≤ (C : ℝ) * (c : ℝ) := by positivity
    have hnonneg' : 0 ≤ (n : ℝ) ^ ((j : ℝ) / (2 * j + 2 : ℕ)) := Real.rpow_nonneg hn_pos.le _
    exact le_of_pow_le_pow_left₀ (Nat.succ_ne_zero (2 * j + 1)) hnonneg (by rw [h1]; exact hpow)
  have hexp_le : (1 : ℝ) / 2 - ε ≤ (j : ℝ) / (2 * j + 2 : ℕ) := by
    have hpos : (0 : ℝ) < (2 * j + 2 : ℕ) := by positivity
    have hsub : (1 : ℝ) / 2 - (j : ℝ) / (2 * j + 2 : ℕ) = (1 : ℝ) / (2 * j + 2 : ℕ) := by
      push_cast; field_simp; ring
    linarith
  have hsqrt : √(n : ℝ) / (n : ℝ) ^ ε ≤ (n : ℝ) ^ ((j : ℝ) / (2 * j + 2 : ℕ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn_pos]
    exact Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le
  have hle : √(n : ℝ) / (n : ℝ) ^ ε ≤ (C : ℝ) * (c : ℝ) := hsqrt.trans hroot
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg c)]
  exact hle
