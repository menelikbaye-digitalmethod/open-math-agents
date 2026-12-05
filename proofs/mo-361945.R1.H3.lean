import OMAReductions.R_mo_361945_R1

open OMA.S_mo_361945
open Filter
open scoped Topology
theorem OMA.solution : OMA.R_mo_361945_R1.H3 := by
  intro h x hx
  have hx0 : 0<x := by linarith
  have hi : x⁻¹ < 1 := (inv_lt_one₀ hx0).mpr hx
  apply Summable.of_norm_bounded_eventually (summable_geometric_of_lt_one (inv_nonneg.mpr hx0.le) hi)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [h] with n hn
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
  calc
    x ^ exponent n ≤ x ^ (-(n:ℝ)) := Real.rpow_le_rpow_of_exponent_le hx.le hn
    _ = (x⁻¹)^n := by rw [Real.rpow_neg hx0.le,Real.rpow_natCast,inv_pow]
