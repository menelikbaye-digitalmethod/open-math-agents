import OMAStatements.S_mo_503572
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_503572.main := by
  intro C _ _ _ _ X hX
  let F : ℕ →+ C :=
    { toFun := fun n => n • X
      map_zero' := zero_nsmul X
      map_add' := fun m n => add_nsmul X m n }
  have hF : F 1 = X := one_nsmul X
  refine ⟨F, ⟨?_, hF⟩, ?_⟩
  · intro m n h
    exact nsmul_le_nsmul_left hX h
  · intro G hG
    exact AddMonoidHom.ext_nat (hG.2.trans hF.symm)
