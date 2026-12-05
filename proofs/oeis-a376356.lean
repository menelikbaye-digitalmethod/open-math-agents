import OMAStatements.S_oeis_a376356
import Mathlib.Tactic
open OMA.S_oeis_a376356

set_option maxRecDepth 100000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a376356.main) := fun h => by
  have := h.le ⟨5256895, 5256905, ⟨by norm_num, by norm_num, by norm_num [digit]; rfl, by norm_num [digit]; rfl,
    fun m hm => by obtain ⟨_, _⟩ := Finset.mem_Ioo.1 hm; interval_cases m <;> norm_num [digit] <;> decide⟩, (rfl : 10 = _)⟩
  simp at this
