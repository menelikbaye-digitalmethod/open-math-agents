import OMAStatements.S_mo_366646

open OMA.S_mo_366646

private def stock : Stock := ⟨1, 1, 1, 1⟩

private def policy : Policy := fun history color =>
  if history.length = 2 ∧ history.countP (fun o => o.result.isSome) = 1 then
    true
  else
    greedy stock history color

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366646.main) := by
  intro h
  have comparison : ¬ expected policy stock 3 ≤ expected (greedy stock) stock 3 := by
    decide +kernel
  exact comparison (h stock 3 policy)