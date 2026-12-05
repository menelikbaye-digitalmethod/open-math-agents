import OMAStatements.S_mo_202568
import Mathlib

open OMA.S_mo_202568

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_202568.main) := fun h => by
  have := h (Fin 2) ![1, 0] ![3 / 4, 1 / 4]
  norm_num [Fin.forall_fin_two, entropy, relativeEntropy] at this
  linarith [Real.log_lt_log (by norm_num) (by norm_num : (1 / 4 : ℝ) < 3 / 4)]
