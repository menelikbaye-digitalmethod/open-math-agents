import OMAStatements.S_mo_476039

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_476039.main := by
  intro T _ _ _ _ _ _ _ D _
  constructor
  · intro Z M Y t g ht
    let cospan : D.trW.LeftFraction M Z := ⟨g, t, ht⟩
    obtain ⟨square, comm⟩ := cospan.exists_rightFraction
    exact ⟨square.X', square.s, square.f, square.hs, comm.symm⟩
  · intro W Z M s h hs
    let span : D.trW.RightFraction M Z := ⟨s, hs, h⟩
    obtain ⟨square, comm⟩ := span.exists_leftFraction
    exact ⟨square.Y', square.s, square.f, square.hs, comm⟩
