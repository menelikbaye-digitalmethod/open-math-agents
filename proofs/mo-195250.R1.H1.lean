import OMAReductions.R_mo_195250_R1

-- Step mo-195250.R1.H1: hypothesis H1 of reduction mo-195250.R1
-- Credit: @simonchenjh98

theorem OMA.solution : OMA.R_mo_195250_R1.H1 := by
  unfold OMA.R_mo_195250_R1.H1
  rintro ⟨A, hA, hbound⟩
  have hA0 : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le_log3 : Real.log 2 ≤ Real.log 3 :=
    (Real.log_le_log_iff (by norm_num) (by norm_num)).mpr (by norm_num)
  refine ⟨2 * (A : ℝ) / Real.log 2, div_pos (by linarith) hlog2_pos, fun N hN => ?_⟩
  obtain ⟨j, hj1, hjle, hodd⟩ := hbound N hN
  refine ⟨j, hj1, ?_, hodd⟩
  have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog2_le_logN : Real.log 2 ≤ Real.log (N : ℝ) :=
    (Real.log_le_log_iff (by norm_num) hNpos).mpr hNR
  have hpowN : ((3 ^ Nat.log 3 N : ℕ) : ℝ) ≤ (N : ℝ) :=
    Nat.cast_le.mpr (Nat.pow_log_le_self 3 (by omega))
  push_cast at hpowN
  have hlog_pow : Real.log ((3 : ℝ) ^ Nat.log 3 N) ≤ Real.log (N : ℝ) :=
    (Real.log_le_log_iff (pow_pos (by norm_num : (0 : ℝ) < 3) _) hNpos).mpr hpowN
  rw [Real.log_pow] at hlog_pow
  have hlog_mul2 : (Nat.log 3 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hlog2_le_log3 (Nat.cast_nonneg _)) hlog_pow
  have hsum : ((Nat.log 3 N : ℝ) + 1) * Real.log 2 ≤ 2 * Real.log (N : ℝ) := by linarith
  have hjR := (Nat.cast_le (α := ℝ)).mpr hjle
  push_cast at hjR
  refine le_of_mul_le_mul_right ?_ hlog2_pos
  have hstep1 : (j : ℝ) * Real.log 2 ≤ (A : ℝ) * (((Nat.log 3 N : ℝ) + 1) * Real.log 2) := by
    have hm := mul_le_mul_of_nonneg_right hjR (le_of_lt hlog2_pos)
    have hr : (A : ℝ) * ((Nat.log 3 N : ℝ) + 1) * Real.log 2 =
        (A : ℝ) * (((Nat.log 3 N : ℝ) + 1) * Real.log 2) := by ring
    linarith
  have hstep2 : (A : ℝ) * (((Nat.log 3 N : ℝ) + 1) * Real.log 2) ≤ (A : ℝ) * (2 * Real.log (N : ℝ)) :=
    mul_le_mul_of_nonneg_left hsum (le_of_lt hA0)
  have hrhs : 2 * (A : ℝ) / Real.log 2 * Real.log (N : ℝ) * Real.log 2 =
      (A : ℝ) * (2 * Real.log (N : ℝ)) := by
    calc 2 * (A : ℝ) / Real.log 2 * Real.log (N : ℝ) * Real.log 2
        = (2 * (A : ℝ) / Real.log 2 * Real.log 2) * Real.log (N : ℝ) := by ring
      _ = (2 * (A : ℝ)) * Real.log (N : ℝ) := by rw [div_mul_cancel₀ _ (ne_of_gt hlog2_pos)]
      _ = (A : ℝ) * (2 * Real.log (N : ℝ)) := by ring
  linarith
