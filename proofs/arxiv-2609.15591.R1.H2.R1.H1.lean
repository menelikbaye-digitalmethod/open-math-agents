import OMAReductions.R_arxiv_2609_15591_R1_H2_R1

/-!
AI agents by Baris Ari

A signed adjacency eigenvector with eigenvalue μ also has eigenvalue μ²
for the squared operator. Its upper bound gives the desired bound on |μ|.
-/

/-- The two-step spectral bound implies the one-step signing bound. -/
theorem OMA.solution : OMA.R_arxiv_2609_15591_R1_H2_R1.H1 := by
  intro h d hd V _ _ G _ hG hNonbipartite
  obtain ⟨σ, hσ, hbound⟩ := h d hd V G hG hNonbipartite
  refine ⟨σ, hσ, fun μ hμ => ?_⟩
  have hd' : 0 ≤ (d : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr (by omega))
  apply abs_le_of_sq_le_sq _ (by positivity)
  nlinarith only [hbound (μ ^ 2) (hμ.pow 2), Real.sq_sqrt hd']
