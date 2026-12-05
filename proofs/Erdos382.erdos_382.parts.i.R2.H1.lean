import OMAReductions.R_Erdos382_erdos_382_parts_i_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos382_erdos_382_parts_i_R2.H1 := by
  unfold OMA.R_Erdos382_erdos_382_parts_i_R2.H1
  intro h ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h (m + 1) (Nat.succ_pos m)
  rw [Filter.eventually_atTop]
  refine ⟨max N 1, fun v hv u huv => ?_⟩
  have hvN : N ≤ v := le_of_max_le_left hv
  have hv1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast le_of_max_le_right hv
  have hb := hN v hvN u huv
  have hx0 : (0 : ℝ) ≤ ((v - u : ℕ) : ℝ) := Nat.cast_nonneg _
  have hxm : ((v - u : ℕ) : ℝ) ^ (m + 1) ≤ (v : ℝ) := by exact_mod_cast hb
  have hexp : (((m + 1 : ℕ) : ℝ))⁻¹ ≤ ε := by
    have : (((m + 1 : ℕ) : ℝ))⁻¹ = 1 / ((m : ℝ) + 1) := by push_cast; rw [inv_eq_one_div]
    rw [this]
    exact hm.le
  calc ((v - u : ℕ) : ℝ) = (((v - u : ℕ) : ℝ) ^ (m + 1)) ^ (((m + 1 : ℕ) : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast hx0 (by omega)).symm
    _ ≤ (v : ℝ) ^ (((m + 1 : ℕ) : ℝ)⁻¹) :=
        Real.rpow_le_rpow (pow_nonneg hx0 _) hxm (by positivity)
    _ ≤ (v : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le hv1 hexp
