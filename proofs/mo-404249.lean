import OMAStatements.S_mo_404249

theorem OMA.solution : type_of% @OMA.S_mo_404249.main := by
  have h1 : OMA.S_mo_404249.commutingPairs (Matrix (Fin 2) (Fin 2) (ZMod 2)) = 88 := by
    decide +kernel
  have h2 : OMA.S_mo_404249.commutingPairs (Function.End (Fin 2)) = 10 := by
    decide +kernel
  have h3 : OMA.S_mo_404249.commutingPairs (Function.End (Fin 3)) = 141 := by
    decide +kernel
  have c1 : Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2)) = 16 := by
    decide +kernel
  have c2 : Fintype.card (Function.End (Fin 2)) = 4 := by
    decide +kernel
  have c3 : Fintype.card (Function.End (Fin 3)) = 27 := by
    decide +kernel
  rw [h1, h2, h3, c1, c2, c3]
  decide
