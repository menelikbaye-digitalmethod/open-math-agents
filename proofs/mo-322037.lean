import OMAStatements.S_mo_322037

open OMA.S_mo_322037 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322037.main) := by
  push Not
  refine ⟨5,4,by decide,by decide,fun i => if i.1<3 then 0 else 1/2,?_,?_,?_⟩
  · intro i; dsimp; split <;> norm_num
  all_goals norm_num [quadratic,Fin.sum_univ_five,Finset.sum_range_succ,Fin.succ]
