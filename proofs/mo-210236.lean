import OMAStatements.S_mo_210236
import Mathlib

open OMA.S_mo_210236

-- Same counterexample as the original proof; evaluate its finite hypotheses together.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_210236.main) := by
  intro h
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have := h ![2 / 5, 1 / 10, 2 / 5] ![2 / 5, 1 / 10, 2 / 5] ![2 / 5, 1 / 10, 2 / 5]
  norm_num [h02, h12, h02.symm, h12.symm, Fin.forall_fin_succ, Fin.sum_univ_succ, pairSum, tripleSum,
    pairDenom, tripleDenom] at this
