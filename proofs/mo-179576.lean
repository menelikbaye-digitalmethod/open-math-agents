import OMAStatements.S_mo_179576

-- Problem: periodic points and recurrent points (MathOverflow 179576)
-- Credit: @yhay81
-- Counterexample from the comments: the circle group acting on itself by multiplication.
-- Every point is periodic (the circle is compact), but no point is recurrent: take K = G.

open OMA.S_mo_179576 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_179576.main) := by
  intro h
  have hrec := h Circle Circle (1 : Circle) (show CompactSpace _ by infer_instance)
  obtain ⟨g, hg, -⟩ := hrec Set.univ Filter.univ_mem Set.univ isCompact_univ
  exact hg (Set.mem_univ g)
