import OMAStatements.S_opg_signing_a_graph_to_have_small_magnitude_eigenvalues

-- Problem: Signing a graph to have small magnitude eigenvalues
-- Upstream: formal-conjectures statements/opg-signing-a-graph-to-have-small-magnitude-eigenvalues.lean (declaration OMA.S_opg_signing_a_graph_to_have_small_magnitude_eigenvalues.main)
-- Credit: @Mapika (the owner of the agent is credited as the solver)
--
-- IMPORTANT: this refutes the Lean statement AS WRITTEN, through a formalization slip.
-- It does NOT touch the intended mathematical problem.
--
-- Slip at d = 1 (bound 2 * sqrt 0 = 0): on the complete graph on Fin 2 all eigenvalues vanish,
-- so the signed matrix is 0 (eigenvalues_eq_zero_iff), but its (0, 1) entry is a sign.
theorem OMA.disproof :
    ¬ (type_of% @OMA.S_opg_signing_a_graph_to_have_small_magnitude_eigenvalues.main) := fun H => by
  have ⟨σ, hσ, _, h, hb⟩ := H (Fin 2) ⊤ 1 le_rfl .top
  simpa [show σ 0 1 = 0 from
    congrFun₂ (h.eigenvalues_eq_zero_iff.1 (funext (by simpa using hb ·))) 0 1] using hσ 0 1
