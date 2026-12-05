import OMAStatements.S_mo_262268
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_262268.main := by
  dsimp [OMA.S_mo_262268.invariant, OMA.S_mo_262268.orbit,
    OMA.S_mo_262268.negD]
  constructor
  · congr 1 <;> norm_num
  · intro h
    rcases h with h | h
    · have := congrArg Prod.snd h
      norm_num at this
    · have := congrArg Prod.snd h
      norm_num at this
