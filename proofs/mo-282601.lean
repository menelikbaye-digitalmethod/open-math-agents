import OMAStatements.S_mo_282601
import Mathlib

open OMA.S_mo_282601

theorem OMA.solution : type_of% @OMA.S_mo_282601.main := by
  have formula : ∀ r : ℝ, 0 < r → roundIntegral r = 4 * Real.pi / r := by
    intro r hr
    unfold roundIntegral sphereK sphereH sphereAreaDensity
    have hf :
        (fun θ : ℝ =>
          ((1 / r) * (1 / r)) * (((1 / r) + (1 / r)) / 2) *
            (r ^ 2 * Real.sin θ)) =
        (fun θ => (1 / r) * Real.sin θ) := by
      funext θ
      field_simp
      <;> ring
    rw [hf, intervalIntegral.integral_const_mul, integral_sin]
    simp only [Real.cos_zero, Real.cos_pi]
    ring
  refine ⟨formula, ?_⟩
  rintro ⟨c, hc⟩
  have h₁ := hc 1 (by norm_num)
  have h₂ := hc 2 (by norm_num)
  rw [formula 1 (by norm_num)] at h₁
  rw [formula 2 (by norm_num)] at h₂
  have hp := Real.pi_pos
  norm_num at h₁ h₂
  linarith
