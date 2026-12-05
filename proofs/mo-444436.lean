import OMAStatements.S_mo_444436
import Mathlib
open CategoryTheory Opposite OMA.S_mo_444436
theorem OMA.solution : type_of% @OMA.S_mo_444436.main := by
  intro M _ points E _ X A B D f g hex
  obtain ⟨hz, hl⟩ := hex
  constructor
  · intro U a
    exact congrArg (fun t : A ⟶ D => t.app (op U.obj) a) hz
  · intro U b hb x
    obtain ⟨V,h,he,hx,ha⟩ := hl U.obj b hb x
    have hv : E V.hom := by
      rw [← Over.w h]
      exact E.comp_mem _ _ he U.property
    exact ⟨⟨V,hv⟩, ⟨h⟩, he,hx,ha⟩
