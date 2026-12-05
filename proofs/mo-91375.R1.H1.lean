import OMAReductions.R_mo_91375_R1

-- Step mo-91375.R1.H1: hypothesis H1 of reduction mo-91375.R1

/-! isLittleO_iff: for c > 0 pick j with c * log 2 * j > 1; Nat.log 2 k * log 2 <= log k turns j * leastTerms k <= k * Nat.log 2 k into leastTerms k <= c * k * log k. -/

theorem OMA.solution : OMA.R_mo_91375_R1.H1 := by
  intro h
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / (c * Real.log 2))
  have hjpos : (0 : ℝ) < j := lt_trans (by positivity) hj
  have hj0 : 0 < j := by exact_mod_cast hjpos
  have hcj : 1 < c * Real.log 2 * j := by
    rw [div_lt_iff₀ (by positivity)] at hj
    linarith
  filter_upwards [h j hj0, Filter.eventually_ge_atTop 1] with k hk hk1
  have hk0 : k ≠ 0 := by omega
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hlogk : 0 ≤ Real.log k := Real.log_nonneg hkR
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hpow : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 hk0
  have hlog : (Nat.log 2 k : ℝ) * Real.log 2 ≤ Real.log k := by
    have : ((2 : ℝ) ^ Nat.log 2 k) ≤ (k : ℝ) := by exact_mod_cast hpow
    have := Real.log_le_log (by positivity) this
    rwa [Real.log_pow] at this
  have hkR' : ((j : ℝ) * (OMA.S_mo_91375.leastTerms k : ℝ)) ≤ (k : ℝ) * (Nat.log 2 k : ℝ) := by
    exact_mod_cast hk
  have hL : (0 : ℝ) ≤ (OMA.S_mo_91375.leastTerms k : ℝ) := by positivity
  have h1 : (j : ℝ) * (OMA.S_mo_91375.leastTerms k : ℝ) * Real.log 2 ≤ (k : ℝ) * Real.log k := by
    calc (j : ℝ) * (OMA.S_mo_91375.leastTerms k : ℝ) * Real.log 2
        ≤ (k : ℝ) * (Nat.log 2 k : ℝ) * Real.log 2 := by gcongr
      _ = (k : ℝ) * ((Nat.log 2 k : ℝ) * Real.log 2) := by ring
      _ ≤ (k : ℝ) * Real.log k := by gcongr
  have hkl : 0 ≤ (k : ℝ) * Real.log k := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hcj.le hL]
