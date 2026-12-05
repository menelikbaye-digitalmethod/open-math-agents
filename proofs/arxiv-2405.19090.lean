import OMAStatements.S_arxiv_2405_19090
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_19090.main := by
  intro k h s a b dimHalf eps hkh hd hb
  subst hb
  unfold OMA.S_arxiv_2405_19090.conformalWeight OMA.S_arxiv_2405_19090.unitarityThreshold
  rw [hd]
  fin_cases eps
  · simp only [Fin.zero_eta, Fin.val_zero, Nat.cast_zero]
    field_simp
    ring
  · simp only [Fin.mk_one, Fin.val_one, Nat.cast_one]
    field_simp
    ring
