import OMAReductions.R_Green76_green_76_variants_weak_net_R1
import Mathlib

open scoped Finset

theorem OMA.solution : OMA.R_Green76_green_76_variants_weak_net_R1.H1 := by
  rintro ⟨C, h⟩
  refine ⟨(C : ℝ), fun k hk A => ?_⟩
  obtain ⟨A', hA', hhit⟩ := h k hk A
  refine ⟨A', ?_, hhit⟩
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hR : (k : ℝ) * (#A' : ℝ) ≤ (C : ℝ) * (#A : ℝ) := by exact_mod_cast hA'
  rw [le_div_iff₀ hk']
  linarith
