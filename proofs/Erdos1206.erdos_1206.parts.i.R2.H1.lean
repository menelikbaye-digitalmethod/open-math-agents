import OMAReductions.R_Erdos1206_erdos_1206_parts_i_R2
import Mathlib

-- Step Erdos1206.erdos_1206.parts.i.R2.H1: hypothesis H1 of reduction Erdos1206.erdos_1206.parts.i.R2
-- Credit: @muhuuh
-- Take c = 1/k: from N ≤ k·|S| we get (1/k)·N ≤ |S| with the same Sidon set S.

open Filter

theorem OMA.solution : OMA.R_Erdos1206_erdos_1206_parts_i_R2.H1 := by
  rintro ⟨k, hk, hev⟩
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨1 / (k : ℝ), one_div_pos.mpr hkpos, ?_⟩
  filter_upwards [hev] with N hN
  obtain ⟨S, hS1, hS2, hS3⟩ := hN
  refine ⟨S, hS1, hS2, ?_⟩
  have h' : (N : ℝ) ≤ (k : ℝ) * (S.card : ℝ) := by exact_mod_cast hS3
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hkpos]
  linarith
