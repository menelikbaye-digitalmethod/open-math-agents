import OMAStatements.S_mo_302661
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_302661.main := by
  intro p q a b hp hq h1 h2
  subst h1 h2
  refine ⟨by ring, by push_cast; ring, a + b, by ring⟩
