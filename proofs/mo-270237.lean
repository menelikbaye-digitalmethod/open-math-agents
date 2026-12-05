import OMAStatements.S_mo_270237
import Mathlib

open OMA.S_mo_270237

theorem OMA.solution : type_of% @OMA.S_mo_270237.main := by
  constructor
  · intro d m y _
    unfold equation
    rw [Nat.pow_mod d 2 2, Nat.add_mod, Nat.pow_mod d 3 4]
    have table : ∀ r s : Fin 4,
        (r.val % 2)^2 % 2 + (s.val + r.val^3 % 4) % 4 = 2 ↔
          s.val = if r.val = 1 then 0 else 2 := by decide
    simpa only [Nat.mod_mod_of_dvd d (show 2 ∣ 4 by decide)] using
      table ⟨d % 4, Nat.mod_lt _ (by decide)⟩ ⟨m*y % 4, Nat.mod_lt _ (by decide)⟩
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> unfold validDate equation <;> decide
