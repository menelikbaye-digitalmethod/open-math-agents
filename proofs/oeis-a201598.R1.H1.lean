import OMAReductions.R_oeis_a201598_R1

-- Step oeis-a201598.R1.H1: hypothesis H1 of reduction oeis-a201598.R1

/-! Nat.log 3 n <= Real.log n for all n (3^(Nat.log 3 n) <= n and log 3 >= 1); cast q - p (p < q) and transfer the fourth-power bound. -/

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

theorem OMA.solution : OMA.R_oeis_a201598_R1.H1 := by
  rintro ⟨C, h⟩
  refine ⟨(C : ℝ), fun p q hp hq hpq hr => ?_⟩
  have h1 := h p q hp hq hpq hr
  calc ((q : ℝ) - (p : ℝ)) = ((q - p : ℕ) : ℝ) := by
        rw [Nat.cast_sub hpq.le]
    _ ≤ ((C * Nat.log 3 p ^ 4 : ℕ) : ℝ) := by exact_mod_cast h1
    _ = (C : ℝ) * ((Nat.log 3 p : ℕ) : ℝ) ^ 4 := by push_cast; ring
    _ ≤ (C : ℝ) * Real.log (p : ℝ) ^ 4 := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (OMA.natLog3_le_realLog p) 4
