import OMAStatements.S_mo_291061

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291061.main) := by
  intro H
  obtain ⟨h, hh⟩ := H (Bool × Bool) Bool (LatticeHom.fst) (LatticeHom.snd)
  have := h.map_inf' (true, false) (false, true)
  have e1 : h.toFun ((true, false) ⊓ (false, true)) = h ((true, false) ⊓ (false, true)) := rfl
  have e2 : h.toFun (true, false) = h (true, false) := rfl
  have e3 : h.toFun (false, true) = h (false, true) := rfl
  rw [e1, e2, e3, hh, hh, hh] at this
  revert this
  decide
