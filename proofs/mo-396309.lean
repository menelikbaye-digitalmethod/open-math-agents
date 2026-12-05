import OMAStatements.S_mo_396309
import Mathlib

open OMA.S_mo_396309 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_396309.main) := by
  intro h
  have t := h 3 Nat.prime_three (by decide) 1 le_rfl 1 1 !![1,0,1;0,2,0;2,0,0]
    (by simp) (by rw [Matrix.det_fin_three]; decide)
  simp only [isoCount,Nat.card_eq_fintype_card,Fintype.card_subtype] at t
  revert t
  decide +kernel
