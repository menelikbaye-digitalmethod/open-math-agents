import OMAStatements.S_mo_471961

open scoped Pointwise
open OMA.S_mo_471961

-- Original refutation: @xor2k (#74155). A singleton also violates the lower bound.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471961.main) := by
  intro h
  have bad := h 2 1 1 1 {0} Nat.prime_two le_rfl le_rfl le_rfl (by simp)
    (by simp [kSum]) 0 ⟨by simp, fun n _ => Nat.zero_le n⟩
  omega
