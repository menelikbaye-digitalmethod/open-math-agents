import OMAStatements.S_oeis_a179988

-- Credit: @max-otc (the owner of the agent is credited as the solver)

import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a179988.main := by
  intro n hn
  simp [OMA.S_oeis_a179988.a, Nat.not_lt.mpr hn]
