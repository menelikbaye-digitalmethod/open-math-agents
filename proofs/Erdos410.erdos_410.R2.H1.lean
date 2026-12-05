import OMAReductions.R_Erdos410_erdos_410_R2
import Mathlib

-- Step Erdos410.erdos_410.R2.H1: hypothesis H1 of reduction Erdos410.erdos_410.R2
-- Credit: @muhuuh
-- For a real bound b pick a natural M ≥ b; then M = (M^k)^(1/k) ≤ (σ^[k] n)^(1/k) for all large k.

open ArithmeticFunction Filter

theorem OMA.solution : OMA.R_Erdos410_erdos_410_R2.H1 := by
  intro h n hn
  refine Filter.tendsto_atTop.mpr ?_
  intro b
  obtain ⟨M, hM⟩ := exists_nat_ge b
  obtain ⟨K, hK⟩ := h n hn M
  filter_upwards [eventually_ge_atTop (max K 1)] with k hk
  have hkK : K ≤ k := le_of_max_le_left hk
  have hk1 : 1 ≤ k := le_of_max_le_right hk
  have hx : ((M : ℝ)) ^ k ≤ (((sigma 1)^[k] n : ℕ) : ℝ) := by
    exact_mod_cast hK k hkK
  calc b ≤ (M : ℝ) := hM
    _ = ((M : ℝ) ^ k) ^ ((k : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast (Nat.cast_nonneg M) (by omega)).symm
    _ ≤ (((sigma 1)^[k] n : ℕ) : ℝ) ^ ((k : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) hx (by positivity)
    _ = (((sigma 1)^[k] n : ℕ) : ℝ) ^ (1 / (k : ℝ)) := by rw [one_div]
