import OMAStatements.S_oeis_a325922
import Mathlib

open OMA.S_oeis_a325922

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a325922.main) := by
  intro h
  have := h 1
  simp [a, oddHumps, exc,
    meander] at this
