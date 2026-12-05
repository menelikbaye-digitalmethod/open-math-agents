import OMAReductions.R_Erdos324_erdos_324_R1

-- Credit: @Oceanswave
open scoped Polynomial

theorem OMA.solution : OMA.R_Erdos324_erdos_324_R1.H1 := by
  rintro ⟨d, c, h⟩
  refine ⟨∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i.val + 1), ?_⟩
  rintro ⟨a, b⟩ ab ⟨u, v⟩ uv eq
  simp [Polynomial.eval_finsetSum] at eq
  rcases le_total a u with au | ua
  · obtain ⟨rfl, rfl⟩ := h a b u v ab uv au eq
    rfl
  · obtain ⟨rfl, rfl⟩ := h u v a b uv ab ua eq.symm
    rfl
