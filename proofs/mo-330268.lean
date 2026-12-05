import OMAStatements.S_mo_330268
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_330268.main := by
  intro n hn
  exact ⟨Polynomial.cyclotomic.irreducible_rat hn, Polynomial.natDegree_cyclotomic n ℚ⟩
