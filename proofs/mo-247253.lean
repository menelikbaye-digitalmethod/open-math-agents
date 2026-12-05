import OMAStatements.S_mo_247253
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_247253.main := by
  constructor
  · exact Complex.ofReal_injective
  constructor
  · refine ⟨Complex.I, Complex.I_ne_zero, ?_⟩
    norm_num [Complex.I_sq]
  · rintro ⟨v, _, hv⟩
    have hs : 0 ≤ v ^ 2 := sq_nonneg v
    nlinarith
