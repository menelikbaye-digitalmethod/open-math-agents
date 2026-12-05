import OMAStatements.S_mo_451308
import Mathlib

open OMA.S_mo_451308

theorem OMA.solution : type_of% @OMA.S_mo_451308.main := by
  intro k _ _ ⟨f, hf⟩
  classical
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset k)
  have h0 : a ≠ 0 := by
    intro h
    apply ha
    simp [h]
  have h1 : a ≠ 1 := by
    intro h
    apply ha
    simp [h]
  let t : kˣ × kˣ := (1, Units.mk0 a h0)
  have h := (hf t (0, 0)).trans (hf t (0, 1)).symm
  have haone : a = 1 := by
    simp [transported, shear, t] at h
    linear_combination -h
  exact h1 haone
