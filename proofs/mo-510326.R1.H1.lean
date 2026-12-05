import OMAReductions.R_mo_510326_R1

-- Step mo-510326.R1.H1: hypothesis H1 of reduction mo-510326.R1

/-! log 3 > 1, so 3^(3^L) <= m gives 3^L < log m and then L <= L log 3 < log log m. -/

theorem OMA.solution : OMA.R_mo_510326_R1.H1 := by
  rintro ⟨N₀, hN⟩
  refine ⟨N₀, fun n hn hodd => ?_⟩
  obtain ⟨k, m, hm3, hnm, hbound⟩ := hN n hn hodd
  refine ⟨k, m, hm3, hnm, ?_⟩
  set L := m.primeFactorsList.length
  have hlog3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have hmR : ((3:ℝ) ^ (3 ^ L)) ≤ (m : ℝ) := by exact_mod_cast hbound
  have h1 : Real.log ((3:ℝ) ^ (3 ^ L)) ≤ Real.log m := Real.log_le_log (by positivity) hmR
  rw [Real.log_pow] at h1
  push_cast at h1
  have hpos : (0:ℝ) < (3:ℝ) ^ L := by positivity
  have h2 : ((3:ℝ) ^ L) < Real.log m := by nlinarith
  have h3 : Real.log ((3:ℝ) ^ L) < Real.log (Real.log m) := Real.log_lt_log hpos h2
  rw [Real.log_pow] at h3
  have hL : (0:ℝ) ≤ L := by positivity
  nlinarith [mul_nonneg hL (by linarith : (0:ℝ) ≤ Real.log 3 - 1)]
