import OMAStatements.S_mo_270672
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_270672.main) := fun h => by
  rcases @h 2 ⟨Nat.prime_two⟩ 2 !![1, 0; 0, 0] with h | h
  · exact absurd (congrFun (congrFun h.1 1) 1) (by decide)
  · exact h ⟨!![1, 0; 0, 0], by decide⟩
