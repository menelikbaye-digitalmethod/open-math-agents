import OMAReductions.R_Erdos323_erdos_323_parts_i_R2

open Filter
open scoped Asymptotics

theorem OMA.solution : OMA.R_Erdos323_erdos_323_parts_i_R2.H1 := by
  intro h k hk ε hε
  obtain ⟨j0, hj0⟩ := exists_nat_gt (1 / ε)
  let j := max j0 1
  have hj1 : 0 < j := lt_of_lt_of_le (by decide : 0 < 1) (le_max_right j0 1)
  have hε_ge : (1 : ℝ) / (j : ℝ) ≤ ε := by
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
    rw [div_le_iff₀ hj_pos]
    have h1 : 1 < ε * (j0 : ℝ) := by
      have := (div_lt_iff₀ hε).mp hj0
      linarith
    have h2 : (j0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast le_max_left j0 1
    nlinarith
  obtain ⟨C, N, hbound⟩ := h k hk j hj1
  rw [Asymptotics.isBigO_iff]
  refine ⟨(C : ℝ), ?_⟩
  filter_upwards [eventually_ge_atTop (max N 1)] with x hx
  have hxN : N ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
  have hx_ge1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
  have hbn : (x : ℝ) ^ j ≤ (C : ℝ) ^ j * (Erdos323.f k k x : ℝ) ^ j * (x : ℝ) := by
    exact_mod_cast hbound x hxN
  have hpow : ((x : ℝ) ^ (1 - 1 / (j : ℝ))) ^ j ≤ ((C : ℝ) * (Erdos323.f k k x : ℝ)) ^ j := by
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
    have hlhs : ((x : ℝ) ^ (1 - 1 / (j : ℝ))) ^ j * (x : ℝ) = (x : ℝ) ^ j := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le, sub_mul, one_mul,
          div_mul_cancel₀ _ hj_pos.ne', Real.rpow_sub hx_pos, Real.rpow_one,
          div_mul_cancel₀ _ hx_pos.ne', Real.rpow_natCast]
    have hmul : ((x : ℝ) ^ (1 - 1 / (j : ℝ))) ^ j * (x : ℝ) ≤
        ((C : ℝ) * (Erdos323.f k k x : ℝ)) ^ j * (x : ℝ) := by
      rw [hlhs, mul_pow]
      exact hbn
    exact le_of_mul_le_mul_right hmul hx_pos
  have hroot : (x : ℝ) ^ (1 - 1 / (j : ℝ)) ≤ (C : ℝ) * (Erdos323.f k k x : ℝ) :=
    le_of_pow_le_pow_left₀ hj1.ne' (by positivity) hpow
  have hexp : (x : ℝ) ^ (1 - ε) ≤ (x : ℝ) ^ (1 - 1 / (j : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hexp.trans hroot
