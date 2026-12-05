import OMAStatements.S_mo_495551

open OMA.S_mo_495551

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4096 in
theorem OMA.solution : type_of% @OMA.S_mo_495551.main :=
  ⟨{s : Finset (Fin 4) // s ∈ ({∅, {0}, {1}, {0,1,2}, {0,1,3}, .univ} : Finset _)}, inferInstance,
    inferInstance, inferInstance, by unfold IsFactorization JoinIrreducible IsJoin ExistsUnique; decide⟩
