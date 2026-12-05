import OMAStatements.S_mo_224211
import Mathlib

open OMA.S_mo_224211

theorem OMA.solution : type_of% @OMA.S_mo_224211.main := by
  constructor
  · intro d hd hne
    have hlt : d < 1 := lt_of_le_of_ne hd.2 hne
    have hprod := mul_pos (sub_pos.mpr hlt) (show 0 < 3 - d by linarith)
    unfold model
    nlinarith
  · intro r
    have old : values 0 = (4, 0) := by norm_num [values]
    have next : values 1 = (1, 3/4) := by norm_num [values]
    have test : values (7/8) = (81/64, 33/64) := by norm_num [values]
    have basic : basicUpdate ∅ (values 1) = {values 1} := by simp [basicUpdate]
    have general : generalUpdate values r (1/2) ∅ (values 0) (values 1) = ∅ := by
      norm_num [generalUpdate, old, next]
    refine ⟨1, 7/8, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp [allowed]
    · cases r <;> norm_num [generalAllowed, forbidden, old, next]
    · rw [basic, general]
      simp
    · rw [basic]
      norm_num [allowed, dominates, next, test]
    · cases r <;> norm_num [general, generalAllowed, forbidden, next, test]
