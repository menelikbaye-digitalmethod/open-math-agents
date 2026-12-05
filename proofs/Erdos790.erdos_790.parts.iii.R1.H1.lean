import OMAReductions.R_Erdos790_erdos_790_parts_iii_R1

open Filter Erdos790

theorem OMA.solution : OMA.R_Erdos790_erdos_790_parts_iii_R1.H1 := by
  classical
  rintro ⟨m, N, hm, h⟩
  have pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  refine ⟨1 / (m : ℝ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨A, sz, bound⟩ := h n hn
  have zero : Guarantees n 0 := fun A _ => ⟨∅, by simp, by simp [DistinctSubsetSumFree], by simp⟩
  have best : Guarantees n (l n) := Nat.findGreatest_spec (Nat.zero_le n) zero
  obtain ⟨B, sub, free, lower⟩ := best A sz
  have key := (Nat.pow_le_pow_left lower m).trans_lt (bound B sub free)
  apply lt_of_not_ge
  intro le
  have upper := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg n) _) le m
  have exponent : (1 - 1 / (m : ℝ)) * m = ((m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    field_simp
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), exponent, Real.rpow_natCast] at upper
  exact (not_le_of_gt key) (by exact_mod_cast upper)
