import OMAStatements.S_mo_342523

theorem OMA.solution : type_of% @OMA.S_mo_342523.main := by
  intro h
  obtain ⟨_, hj⟩ := h ℤˣ ℤˣ PUnit (MonoidHom.id _) 1 1 1
    (fun x y => (mul_inv_cancel_comm x y).symm) (fun x y => (mul_inv_cancel_comm x y).symm)
    (by simp) (fun _ _ => Subsingleton.elim _ _) (fun _ hx _ => hx) (-1)
  simp at hj
