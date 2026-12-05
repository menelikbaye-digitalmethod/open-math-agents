import OMAStatements.S_oeis_a121553
import Mathlib

open OMA.S_oeis_a121553 in
theorem OMA.solution : type_of% @OMA.S_oeis_a121553.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
    show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
  apply @Int.cast_injective ℚ
  simp only [a]
  push_cast [Nat.factorial_succ, Nat.cast_choose_two]
  ring
