import OMAStatements.S_oeis_a286282
import Mathlib

open OMA.S_oeis_a286282 in
theorem OMA.solution : type_of% @OMA.S_oeis_a286282.main := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩ <;> obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn <;>
    simp [a, c] <;> ring
