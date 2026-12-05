import OMAStatements.S_oeis_a142243
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a142243.main) := by
  intro h
  have h3 := h 3 (by norm_num)
  simp [OMA.S_oeis_a142243.s, OMA.S_oeis_a142243.T, Finset.sum_range_succ, Nat.choose] at h3
