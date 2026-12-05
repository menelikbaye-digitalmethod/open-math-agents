import OMAReductions.R_Erdos5_erdos_5_variants_hildebrand_maier_R1

open Real in
theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_R1.H2 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (16:ℝ)] with n h
  have hL := log_pos (by linarith : (1:ℝ) < n)
  have h8 := log_le_sub_one_of_pos (x := n / 2^3) (by positivity)
  have hB := log_le_log (by positivity) (by nlinarith : (n:ℝ)^2+1 ≤ n^3)
  have := Chebyshev.pi_ge (n^2)
  rw [log_div (by positivity) (by norm_num)] at h8
  simp [div_le_iff₀, hL] at h8 hB this
  have hp := Nat.nth_lt_of_lt_count (Nat.cast_lt.1 (by nlinarith [log_two_gt_d9, log_two_lt_d9, sq_nonneg (n:ℝ)] : (n:ℝ) < Nat.primeCounting (n^2)))
  have := Nat.add_two_le_nth_prime n
  exact ⟨hL, log_le_log (by linarith) (by norm_cast; omega), by simpa using log_le_log (by norm_cast; omega) (Nat.cast_le.2 (Nat.le_of_lt_succ hp))⟩
