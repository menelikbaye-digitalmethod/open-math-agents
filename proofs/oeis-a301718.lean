import OMAStatements.S_oeis_a301718

-- The recurrence and bounds are from the original proof by @Genbox.

open OMA.S_oeis_a301718 Filter Topology

private theorem shift (n : ℕ) : shell (n + 6) = shell (n + 1) + 28 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change shell (n + 7) = shell (n + 2) + 28
    rw [shell, ih]
    omega

private theorem bounds (n : ℕ) : 28 * n ≤ 5 * shell n + 5 ∧ 5 * shell n ≤ 28 * n + 5 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 6
    · interval_cases n <;> decide
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 6 := ⟨n - 6, by omega⟩
      obtain ⟨hl, hu⟩ := ih (k + 1) (by omega)
      rw [shift]
      omega

theorem OMA.solution : type_of% @OMA.S_oeis_a301718.main := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨hl, hu⟩ := bounds n
  rify at hl hu
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> field_simp <;> linarith
