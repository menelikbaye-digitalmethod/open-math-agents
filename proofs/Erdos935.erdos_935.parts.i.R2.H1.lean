import OMAReductions.R_Erdos935_erdos_935_parts_i_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos935_erdos_935_parts_i_R2.H1 := by
  unfold OMA.R_Erdos935_erdos_935_parts_i_R2.H1
  intro h ε hε ℓ hℓ
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  filter_upwards [h (j + 1) (Nat.succ_pos j) ℓ hℓ, Filter.eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  set B := Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) with hB
  have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg _
  have hlt : (B : ℝ) ^ (j + 1) < (n : ℝ) ^ (2 * (j + 1) + 1) := by exact_mod_cast hn
  have hexp : 2 + 1 / ((j : ℝ) + 1) ≤ 2 + ε := by linarith
  have e : ((n : ℝ) ^ (2 * (j + 1) + 1)) ^ (((j + 1 : ℕ) : ℝ))⁻¹ = (n : ℝ) ^ (2 + 1 / ((j : ℝ) + 1)) := by
    rw [← Real.rpow_natCast (n : ℝ) (2 * (j + 1) + 1), ← Real.rpow_mul hn0]
    congr 1
    push_cast
    field_simp <;> ring
  calc (B : ℝ) = ((B : ℝ) ^ (j + 1)) ^ (((j + 1 : ℕ) : ℝ))⁻¹ :=
        (Real.pow_rpow_inv_natCast hB0 (by omega)).symm
    _ < ((n : ℝ) ^ (2 * (j + 1) + 1)) ^ (((j + 1 : ℕ) : ℝ))⁻¹ :=
        Real.rpow_lt_rpow (pow_nonneg hB0 _) hlt (by positivity)
    _ = (n : ℝ) ^ (2 + 1 / ((j : ℝ) + 1)) := e
    _ ≤ (n : ℝ) ^ (2 + ε) := Real.rpow_le_rpow_of_exponent_le hn1' hexp
