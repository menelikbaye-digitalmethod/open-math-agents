import OMAStatements.S_mo_369974
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_369974.main := by
  intro Class mem isSet hNF hSep
  obtain ⟨u, hu, huAll⟩ := hNF
  obtain ⟨r, hr, hrSep⟩ := hSep u hu
  have hru := (huAll r hr).2 rfl
  have h := hrSep r hr
  have hn : ¬ mem r r := fun hrr => (h.1 hrr).2 hrr
  exact hn (h.2 ⟨hru, hn⟩)
