import OMAReductions.R_Erdos317_erdos_317_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos317_erdos_317_R2.H1 := by
  unfold OMA.R_Erdos317_erdos_317_R2.H1
  rintro ⟨C, hC⟩
  refine ⟨(C : ℝ) + 1, by positivity, fun n hn => ?_⟩
  obtain ⟨δ, hδ, h0, hlt⟩ := hC n hn
  refine ⟨δ, hδ, ?_⟩
  have e : ((|∑ k, (δ k) / ((k : ℚ) + 1)| : ℚ) : ℝ) = |∑ k : Fin n, ((δ k : ℚ) : ℝ) / ((k : ℝ) + 1)| := by
    push_cast
    rfl
  have h0' : (0 : ℝ) < ((|∑ k, (δ k) / ((k : ℚ) + 1)| : ℚ) : ℝ) := by exact_mod_cast h0
  have hlt' : (2 : ℝ) ^ n * ((|∑ k, (δ k) / ((k : ℚ) + 1)| : ℚ) : ℝ) < (C : ℝ) := by exact_mod_cast hlt
  rw [e] at h0' hlt'
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  show 0 < |∑ k : Fin n, ((δ k : ℚ) : ℝ) / ((k : ℝ) + 1)| ∧
    |∑ k : Fin n, ((δ k : ℚ) : ℝ) / ((k : ℝ) + 1)| < ((C : ℝ) + 1) / 2 ^ n
  refine ⟨h0', ?_⟩
  rw [lt_div_iff₀ h2]
  nlinarith
