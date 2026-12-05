import OMAStatements.S_mo_446675
import Mathlib
open MeasureTheory OMA.S_mo_446675

theorem OMA.solution : type_of% @OMA.S_mo_446675.main := by
  intro X _ _ μ _ f
  exact ⟨fun _ => f, continuous_const, integrable_const _, by simp⟩
