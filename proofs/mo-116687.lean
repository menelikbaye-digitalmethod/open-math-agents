import OMAStatements.S_mo_116687
import Mathlib

open OMA.S_mo_116687

theorem OMA.solution : type_of% @OMA.S_mo_116687.main := by
  intro p _ a b
  split_ifs with h
  · subst h
    rw [Finset.card_eq_one]
    exact ⟨a, by ext x; simp [sub_eq_zero, eq_comm]⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    exact h ((sub_eq_zero.mp hx.1).trans (sub_eq_zero.mp hx.2).symm)
