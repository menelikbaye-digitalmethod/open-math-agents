import OMAReductions.R_oeis_a287238_R1

-- Step oeis-a287238.R1.H1: hypothesis H1 of reduction oeis-a287238.R1

/-! Nat.log 3 n <= Real.log n for all n (3^(Nat.log 3 n) <= n and log 3 >= 1), so the Nat.log power bound transfers to Real.log. -/

theorem OMA.natLog3_le_realLog (n : ℕ) : ((Nat.log 3 n : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h3 : (1 : ℝ) ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have hpow : (3 : ℝ) ^ (Nat.log 3 n) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 3 hn.ne'
  have hlog : Real.log ((3 : ℝ) ^ (Nat.log 3 n)) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hk : (0 : ℝ) ≤ (Nat.log 3 n : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem OMA.solution : OMA.R_oeis_a287238_R1.H1 := by
  rintro ⟨k, hk, C, N, h⟩
  refine ⟨(k : ℝ), by exact_mod_cast hk, (C : ℝ), N, fun n he hN => ?_⟩
  rw [Real.rpow_natCast]
  calc (OMA.S_oeis_a287238.preimageCount n : ℝ)
        ≤ ((C * Nat.log 3 n ^ k : ℕ) : ℝ) := by exact_mod_cast h n he hN
    _ = (C : ℝ) * ((Nat.log 3 n : ℕ) : ℝ) ^ k := by push_cast; ring
    _ ≤ (C : ℝ) * (Real.log (n : ℝ)) ^ k := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (OMA.natLog3_le_realLog n) k
