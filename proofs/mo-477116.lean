import OMAStatements.S_mo_477116
import Mathlib

open OMA.S_mo_477116

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_477116.main) := by
  intro h
  obtain ⟨t, ht, ha⟩ := h 1 (fun b => add_comm _ _)
  have p := ht 2 1 (fun i => if i = 0 then some 0 else none) (fun _ => 0) 0
  have q := ht 2 1 (fun i => if i = 1 then some 0 else none) (fun _ => 0) 0
  have r := ht 2 1 (fun _ => some 0) (fun _ => 0) 0
  simp [Fin.sum_univ_two, ha] at p q r
  rw [p, q] at r
  have hn : (1 : Label) + 1 ≠ 1 := by decide
  exact hn r
