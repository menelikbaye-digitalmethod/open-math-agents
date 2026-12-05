import OMAStatements.S_mo_308189

open Polynomial OMA.S_mo_308189 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308189.main) := by
  intro h
  obtain ⟨_, ⟨⟨w,hw,rfl⟩,_⟩,H⟩ := h (X+C 3) (by simp) fun w hw e => by
    rw [eval_add,eval_X,eval_C,add_eq_zero_iff_eq_neg] at e
    norm_num [e] at hw
  have := H 1 (-1) (by simp) (by simp)
  have b := norm_add_le w (3:ℂ)
  norm_num [rotationBound,hw] at this b
  linarith
