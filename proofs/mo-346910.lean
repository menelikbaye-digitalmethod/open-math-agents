import OMAStatements.S_mo_346910
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_346910.main := by
  intro n hn
  exact ⟨MvPolynomial.esymmAlgEquiv (Fin n) ℂ (Fintype.card_fin n)⟩
