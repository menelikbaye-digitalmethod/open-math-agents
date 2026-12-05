import OMAStatements.S_mo_331165
open OMA.S_mo_331165 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_331165.main) := fun h => by
  let ⟨_, e⟩ := h 1 (fun _ => Pi.single 0 1) (differentiable_const _) (fun _ => one_pos) (differentiable_const _) (by simp [divField, coordDeriv, current]) 0
  simpa [grad, coordDeriv] using congrFun e 0
