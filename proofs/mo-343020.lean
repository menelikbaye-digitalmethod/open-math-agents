import OMAStatements.S_mo_343020

theorem OMA.solution : type_of% @OMA.S_mo_343020.main := by
  intro a b ha
  let r := Real.sqrt a
  have hr : r ^ 2 = a := Real.sq_sqrt ha
  have hpos : 0 ≤ r := Real.sqrt_nonneg a
  have hne : 1 + r ≠ 0 := by positivity
  refine ⟨fun x => r * x + b / (1 + r), ?_, ?_⟩
  · fun_prop
  · intro x
    dsimp
    field_simp
    rw [← hr]
    ring