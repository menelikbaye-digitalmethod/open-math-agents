import OMAReductions.R_Erdos456_erdos_456_parts_ii_R2
import Mathlib

-- Step Erdos456.erdos_456.parts.ii.R2.H1: hypothesis H1 of reduction Erdos456.erdos_456.parts.ii.R2
-- Credit: @muhuuh
-- Keep the same density-one set A. For a real bound b pick a natural M ≥ b; eventually along A,
-- 0 < m(n) and M·m(n) ≤ p(n), so p(n)/m(n) ≥ M ≥ b.

open Filter
open scoped Topology

theorem OMA.solution : OMA.R_Erdos456_erdos_456_parts_ii_R2.H1 := by
  rintro ⟨A, hA, hM⟩
  refine ⟨A, hA, ?_⟩
  refine Filter.tendsto_atTop.mpr (fun b => ?_)
  obtain ⟨M, hMb⟩ := exists_nat_ge b
  filter_upwards [hM M] with n hn
  obtain ⟨hm0, hle⟩ := hn
  have hmR : (0 : ℝ) < (Erdos456.m n : ℝ) := by exact_mod_cast hm0
  have hleR : (M : ℝ) * (Erdos456.m n : ℝ) ≤ (Erdos456.p n : ℝ) := by exact_mod_cast hle
  rw [le_div_iff₀ hmR]
  nlinarith [mul_le_mul_of_nonneg_right hMb hmR.le]
