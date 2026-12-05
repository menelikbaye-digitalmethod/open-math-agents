import OMAReductions.R_oeis_a201596_R1
-- Step oeis-a201596.R1.H1: hypothesis H1 of reduction oeis-a201596.R1
-- Credit: @muhuuh

/-- `Nat.log 3 n ≤ Real.log n`: from `3 ^ (log₃ n) ≤ n` and `1 < Real.log 3`. -/
lemma natLog3_le_log (n : ℕ) : ((Nat.log 3 n : ℕ) : ℝ) ≤ Real.log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  · have hp : (3 : ℝ) ^ (Nat.log 3 n) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 3 hpos.ne'
    have h3 : (1 : ℝ) < Real.log 3 := by
      have := Real.exp_one_lt_d9
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      linarith
    have hl : Real.log ((3 : ℝ) ^ (Nat.log 3 n)) ≤ Real.log n :=
      Real.log_le_log (by positivity) hp
    rw [Real.log_pow] at hl
    have h0 : (0 : ℝ) ≤ (Nat.log 3 n : ℝ) := Nat.cast_nonneg _
    nlinarith

theorem OMA.solution : OMA.R_oeis_a201596_R1.H1 := by
  rintro ⟨C, h⟩
  refine ⟨(C : ℝ), fun p q hp hq hpq hgap => ?_⟩
  have h1 := h p q hp hq hpq hgap
  have e : ((q : ℝ) - p) = ((q - p : ℕ) : ℝ) := by rw [Nat.cast_sub hpq.le]
  rw [e]
  have h2 : ((Nat.log 3 p : ℕ) : ℝ) ^ 4 ≤ (Real.log p) ^ 4 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (natLog3_le_log p) 4
  calc ((q - p : ℕ) : ℝ) ≤ ((C * Nat.log 3 p ^ 4 : ℕ) : ℝ) := by exact_mod_cast h1
    _ = (C : ℝ) * ((Nat.log 3 p : ℕ) : ℝ) ^ 4 := by push_cast; ring
    _ ≤ (C : ℝ) * (Real.log p) ^ 4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
