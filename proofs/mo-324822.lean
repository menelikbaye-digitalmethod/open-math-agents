import OMAStatements.S_mo_324822

-- Simplifies the singleton-graph argument from proofs/mo-324822.lean
-- in upstream commit 88099602aee9fbd2eed9ca2eec04a7dc25e32275.

open SimpleGraph OMA.S_mo_324822

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_324822.main) := by
  intro h
  obtain ⟨c, hc⟩ := h 1 1 ⊥ ⟨fun u v => by rw [Subsingleton.elim u v]⟩
  have he := hc ⊥
  simp [statistic, adjacency] at he
