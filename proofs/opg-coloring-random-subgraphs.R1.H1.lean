import OMAReductions.R_opg_coloring_random_subgraphs_R1
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_opg_coloring_random_subgraphs_R1.H1 := by
  unfold OMA.R_opg_coloring_random_subgraphs_R1.H1
  rintro ⟨m, hm⟩
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have gen : ∀ x L E : ℝ, 0 ≤ x → 0 ≤ L → x < ((m : ℝ) + 1) * (L * E) →
      1 / ((m : ℝ) + 1) * x / L < E := by
    intro x L E hx hL h
    have hL' : 0 < L := by
      rcases hL.lt_or_eq with h' | h'
      · exact h'
      · rw [← h'] at h
        simp at h
        linarith
    rw [div_lt_iff₀ hL', one_div_mul_eq_div, div_lt_iff₀ hm1]
    linarith
  refine ⟨1 / ((m : ℝ) + 1), by positivity, fun V _ _ G _ h2 => ?_⟩
  exact gen _ _ _ (Nat.cast_nonneg _) (Real.log_natCast_nonneg _) (hm V G h2)
