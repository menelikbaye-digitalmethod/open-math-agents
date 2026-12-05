import OMAReductions.R_Erdos18_erdos_18c_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos18_erdos_18c_R1.H1 := by
  rintro ⟨k, N, h⟩
  refine ⟨((k + 1 : ℕ) : ℝ), by positivity, ?_⟩
  have hlog : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ^ k < Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  filter_upwards [Filter.eventually_ge_atTop N, Filter.eventually_ge_atTop 2, hlog] with n hN hn2 hl
  have h1 : Erdos18.practicalH n.factorial ≤ (Nat.log 2 n) ^ k := by
    unfold Erdos18.practicalH
    apply Finset.sup_le
    intro m hm
    rw [Finset.mem_Icc] at hm
    obtain ⟨B, hB, hsum, hcard⟩ := h n hN m hm.1 hm.2
    refine le_trans (Nat.sInf_le ⟨B, ?_, rfl, B, subset_rfl, hsum.symm⟩) hcard
    intro d hd
    rw [Nat.mem_divisors]
    exact ⟨hB d hd, (Nat.factorial_pos n).ne'⟩
  have hL : ((Nat.log 2 n : ℕ) : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hL2 : ((Nat.log 2 n : ℕ) : ℝ) ≤ 2 * Real.log n := by
    have hLn : (0 : ℝ) ≤ ((Nat.log 2 n : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hpos2 : (0 : ℝ) < 2 ^ k := by positivity
  have hlpos : 0 < Real.log (n : ℝ) := lt_trans hpos2 hl
  rw [Real.rpow_natCast]
  calc (Erdos18.practicalH n.factorial : ℝ) ≤ (((Nat.log 2 n) ^ k : ℕ) : ℝ) := by exact_mod_cast h1
    _ = ((Nat.log 2 n : ℕ) : ℝ) ^ k := by push_cast; ring
    _ ≤ (2 * Real.log n) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hL2 k
    _ = 2 ^ k * Real.log n ^ k := mul_pow _ _ _
    _ < Real.log n * Real.log n ^ k := mul_lt_mul_of_pos_right hl (pow_pos hlpos k)
    _ = Real.log n ^ (k + 1) := (pow_succ' _ _).symm

