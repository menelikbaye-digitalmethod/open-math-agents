import OMAStatements.S_oeis_a275482
import Mathlib

open OMA.S_oeis_a275482

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a275482.main) := by
  intro h
  obtain ⟨n, hn⟩ := h.2 0
  cases n with
  | zero =>
      simp [term, history] at hn
  | succ n =>
      simp [term, history,
        next] at hn
