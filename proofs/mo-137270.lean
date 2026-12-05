import OMAStatements.S_mo_137270
import Mathlib

open OMA.S_mo_137270

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137270.main) := by
  rintro ⟨R, hR⟩
  let p : Ω := ⟨0, by constructor <;> norm_num⟩
  have hz := hR (fun _ => 0) contDiff_const p
  have ho := hR (fun _ => 1) contDiff_const p
  simp [A] at hz ho
  linarith
