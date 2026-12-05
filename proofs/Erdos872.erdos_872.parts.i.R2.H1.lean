import OMAReductions.R_Erdos872_erdos_872_parts_i_R2
import Mathlib

-- Step Erdos872.erdos_872.parts.i.R2.H1: hypothesis H1 of reduction Erdos872.erdos_872.parts.i.R2
-- Credit: @muhuuh
-- Take ε = 1/k: from n ≤ k · L(n) we get L(n) ≥ n / k.

theorem OMA.solution : OMA.R_Erdos872_erdos_872_parts_i_R2.H1 := by
  rintro ⟨k, hk, hev⟩
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨1 / (k : ℝ), one_div_pos.mpr hkpos, ?_⟩
  filter_upwards [hev] with n hn
  have hn' : (n : ℝ) ≤ (k : ℝ) * (Erdos872.L n : ℝ) := by exact_mod_cast hn
  rw [ge_iff_le, div_mul_eq_mul_div, one_mul, div_le_iff₀ hkpos]
  linarith
