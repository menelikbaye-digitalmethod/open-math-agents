import OMAStatements.S_oeis_a256283
import Mathlib
set_option maxRecDepth 100000 in
theorem OMA.a256283_t1 : OMA.S_oeis_a256283.term 193 = 295 := by rfl
set_option maxRecDepth 100000 in
theorem OMA.a256283_t2 : OMA.S_oeis_a256283.term 342 = 295 := by rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a256283.main) := by
  rintro ⟨first, -, h2⟩
  have a := h2 193
  have b := h2 342
  rw [OMA.a256283_t1] at a
  rw [OMA.a256283_t2] at b
  omega
