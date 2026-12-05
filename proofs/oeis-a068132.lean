import OMAStatements.S_oeis_a068132
import Mathlib

open OMA.S_oeis_a068132 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a068132.main) := by
  intro h
  obtain ⟨n, h1, h2⟩ := h 0 0
  exact Nat.getLast_digit_ne_zero 10 h1.ne' (List.sum_eq_zero_iff.1 (h2.trans (by decide)) _ (List.getLast_mem _))
