import OMAStatements.S_mo_448750

-- Original proof by @Stefano299 (commit 212e2760e312982ea3219e1cfbdc7fca11e3ac6d).
-- Reindex the supremum by the subtype of members of C.
-- Closedness supplies each double-complement identity without a membership case split.
theorem OMA.solution : type_of% @OMA.S_mo_448750.main := by
  intro 𝕜 _ H _ _ _ C hC
  have h1 : (⨆ Z ∈ C, Zᗮ)ᗮ = sInf C := by
    rw [iSup_subtype', ← Submodule.iInf_orthogonal, sInf_eq_iInf']
    exact iInf_congr fun Z => by
      rw [Submodule.orthogonal_orthogonal_eq_closure,
        (hC Z Z.property).submodule_topologicalClosure_eq]
  rw [← h1, Submodule.orthogonal_orthogonal_eq_closure]
