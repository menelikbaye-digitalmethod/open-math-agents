import OMAStatements.S_mo_18633

open AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_18633.main := by
  intro X
  exact ⟨fun h _ _ hU hV => by have := h; exact hU.inf hV,
    fun h => isAffineHom_diagonal_iff.2 fun _ _ _ _ _ _ => h _ _,
    fun h _ _ hU hV => by have := h; exact hU.inf hV⟩
