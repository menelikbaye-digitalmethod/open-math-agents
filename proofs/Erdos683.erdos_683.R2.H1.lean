import OMAReductions.R_Erdos683_erdos_683_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos683_erdos_683_R2.H1 := by
  rintro ⟨m, hm, h⟩
  have hm' : (m : ℝ) ≠ 0 := by positivity
  refine ⟨(m : ℝ)⁻¹, by positivity, ?_⟩
  intro n k hk
  rcases h n k hk with h1 | h1
  · exact le_trans (min_le_left _ _) (Nat.cast_le.mpr h1)
  · apply le_trans (min_le_right _ _)
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have hP0 : (0 : ℝ) ≤ (Erdos683.P n k : ℝ) := by positivity
    have e : (k : ℝ) ^ (1 + (m : ℝ)⁻¹) = ((k : ℝ) ^ (m + 1)) ^ ((m : ℝ)⁻¹) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk0]
      congr 1
      push_cast
      field_simp
    rw [e, ← Real.pow_rpow_inv_natCast hP0 (by omega : m ≠ 0)]
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    exact_mod_cast h1
