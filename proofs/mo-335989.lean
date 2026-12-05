import OMAStatements.S_mo_335989
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_335989.main := by
  intro L K blocks hb x hx
  rw [Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_fin]
  intro i _
  exact (Finset.sum_pos (fun j _ => hx j) (hb i)).ne'

