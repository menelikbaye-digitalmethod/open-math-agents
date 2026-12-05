import OMAStatements.S_mo_298885
import Mathlib
open OMA.S_mo_298885

theorem OMA.solution : type_of% @OMA.S_mo_298885.main := by
  intro K _ ⟨F, h⟩
  let G : Extension K := ⟨1, F.x + 1, F.x + 1, 0, by simp, by simp, by simp⟩
  obtain ⟨a,b,hab,_,hinv,_⟩ := h G
  have e : a * F.x = (F.x + 1) * a := hab.2.1
  have ha : a = 0 := by linear_combination -e
  simp [ha] at hinv
