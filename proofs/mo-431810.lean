import OMAStatements.S_mo_431810

open OMA.S_mo_431810

theorem OMA.solution : type_of% @OMA.S_mo_431810.main := by
  intro a b c z hz
  have hnz : z ≠ 0 := by
    intro he
    rw [he] at hz
    norm_num at hz
  refine ⟨![1,z,z^2,z^3,z^4],rfl,?_⟩
  funext j
  fin_cases j <;>
    simp [periodic,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;>
    field_simp [hnz] <;>
    (first | ring1 | (linear_combination a*hz; done) | linear_combination -c*hz)