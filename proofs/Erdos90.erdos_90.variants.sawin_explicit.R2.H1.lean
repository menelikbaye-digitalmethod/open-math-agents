import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R2.H1 := by
  intro h
  refine h.mono ?_
  intro n hn
  simp only [Set.mem_setOf_eq] at hn ⊢
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hu0 : (0 : ℝ) ≤ (Erdos90.maxUnitDistances n : ℝ) := by positivity
  have e : (1.014114 : ℝ) = ((1014114 : ℕ) : ℝ) * ((1000000 : ℕ) : ℝ)⁻¹ := by norm_num
  rw [e, Real.rpow_mul hn0, Real.rpow_natCast,
    ← Real.pow_rpow_inv_natCast hu0 (by norm_num : (1000000 : ℕ) ≠ 0)]
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  exact_mod_cast hn
