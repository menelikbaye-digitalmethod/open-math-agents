import OMAStatements.S_oeis_a006990
import Mathlib

open OMA.S_oeis_a006990

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a006990.main) := by
  intro c
  have e : a 2 = 2 := by unfold a; exact IsGreatest.csSup_eq ⟨⟨by decide, by decide⟩, fun _ h => h.2⟩
  have h := c 2 (by decide)
  norm_num [e] at h
