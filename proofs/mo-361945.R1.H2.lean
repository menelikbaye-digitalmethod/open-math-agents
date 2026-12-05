import OMAReductions.R_mo_361945_R1

open OMA.S_mo_361945
open Filter
open scoped Topology
theorem OMA.solution : OMA.R_mo_361945_R1.H2 := by
  intro x y hx hxy hs
  have h := hs.tendsto_atTop_zero.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
  have hy : 0<y := by linarith
  apply Summable.of_norm_bounded_eventually hs
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [h] with n hn
  change x ^ exponent n < 1 at hn
  have he : exponent n ≤ 0 := by
    by_contra! hpos
    exact (not_lt_of_ge (Real.one_lt_rpow hx hpos).le) hn
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hy.le _)]
  exact Real.rpow_le_rpow_of_nonpos (by linarith) hxy he
