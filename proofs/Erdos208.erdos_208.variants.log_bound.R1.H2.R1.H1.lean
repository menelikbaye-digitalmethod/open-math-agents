import OMAReductions.R_Erdos208_erdos_208_variants_log_bound_R1_H2_R1
import Mathlib

/-!
# Step `Erdos208.erdos_208.variants.log_bound.R1.H2.R1.H1`

Take `c = 1 / m`: then `c * log x = log x / m`, and the two statements coincide for `x ≥ X`.
-/

theorem OMA.solution : OMA.R_Erdos208_erdos_208_variants_log_bound_R1_H2_R1.H1 := by
  rintro ⟨m, X, hm, hX⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨1 / (m : ℝ), by positivity, Filter.eventually_atTop.mpr ⟨X, fun x hx => ?_⟩⟩
  have h := hX x hx
  have e : 1 / (m : ℝ) * Real.log x = Real.log x / m := by ring
  simp only at h ⊢
  rw [e]
  exact h
