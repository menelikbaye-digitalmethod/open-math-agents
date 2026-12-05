import OMAReductions.R_Erdos462_erdos_462_R2
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos462_erdos_462_R2.H1 := by
  rintro ⟨C, c, hC, hc, hev⟩
  refine ⟨4 * C, c, by positivity, hc, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with x hx hx1
  refine hx.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl ?_) (fun n _ _ => by positivity))
  apply Nat.le_floor
  push_cast
  have hs : (Nat.sqrt x : ℝ) ≤ Real.sqrt x := Real.nat_sqrt_le_real_sqrt
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx1
  have hL : (Nat.log 2 x : ℝ) ≤ 2 * Real.log x := by
    have h2 : ((2 : ℕ) : ℝ) ^ (Nat.log 2 x) ≤ (x : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    have h4 := Real.log_two_gt_d9
    push_cast at h3
    have hL0 : (0 : ℝ) ≤ Nat.log 2 x := by positivity
    nlinarith
  have hL0 : (0 : ℝ) ≤ Nat.log 2 x := by positivity
  have hC0 : (0 : ℝ) ≤ C := by positivity
  have key : (C : ℝ) * (Nat.sqrt x : ℝ) * (Nat.log 2 x : ℝ) ^ 2
      ≤ (C : ℝ) * Real.sqrt x * (2 * Real.log x) ^ 2 := by
    gcongr
  nlinarith [key]
