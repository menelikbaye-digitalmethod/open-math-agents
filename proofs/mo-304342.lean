import OMAStatements.S_mo_304342

theorem OMA.solution : type_of% @OMA.S_mo_304342.main := by
  intro x
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [OMA.S_mo_304342.A, Matrix.mulVec, dotProduct, Fin.sum_univ_six] using congrFun h 0
    · simpa [OMA.S_mo_304342.A, Matrix.mulVec, dotProduct, Fin.sum_univ_six] using congrFun h 1
    · simpa [OMA.S_mo_304342.A, Matrix.mulVec, dotProduct, Fin.sum_univ_six] using congrFun h 2
    · simpa [OMA.S_mo_304342.A, Matrix.mulVec, dotProduct, Fin.sum_univ_six] using congrFun h 3
  · rintro ⟨h0, h1, h2, h3⟩
    ext i
    fin_cases i <;>
      simp [OMA.S_mo_304342.A, Matrix.mulVec, dotProduct, Fin.sum_univ_six, h0, h1, h2, h3]
