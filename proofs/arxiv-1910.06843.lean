import OMAStatements.S_arxiv_1910_06843

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_06843.main := by
  intro a d μ α _ _
  ext ⟨x, y⟩
  simp only [Set.mem_preimage, OMA.S_arxiv_1910_06843.withRectangle, Set.mem_setOf_eq,
    Prod.swap_prod_mk, YoungDiagram.mem_transpose]
  tauto
