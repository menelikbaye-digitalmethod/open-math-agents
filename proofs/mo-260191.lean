import OMAStatements.S_mo_260191
import Mathlib
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_260191.main := by
  let r : Fin (2 + 1) → Fin 3 → Fin 3 → Bool := fun i x y =>
    if i = 0 then decide (x = y) else if i = 1 then decide (y - x = 1) else decide (y - x = 2)
  let q : Fin 3 → Fin 3 → Bool := fun t x => decide (x = t ∨ x = t + 1)
  let lambda : Fin (2 + 1) → Nat := fun i => if i = 0 then 2 else 1
  refine ⟨3, 3, 2, r, q, lambda, ?_⟩
  unfold OMA.S_mo_260191.IsAssociationScheme OMA.S_mo_260191.IsPBIBD ExistsUnique
  decide
