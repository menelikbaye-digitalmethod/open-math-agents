import OMAStatements.S_mo_150415
import Mathlib
open CategoryTheory HomotopicalAlgebra OMA.S_mo_150415
theorem OMA.solution : type_of% @OMA.S_mo_150415.main := by
  intro C _ _ _ A B L _ _ h hsat loc
  obtain ⟨_, inc, inst⟩ := loc
  rw [sup_eq_right.mpr h] at inst
  letI := inst
  apply le_antisymm inc
  intro X Y f hf
  let F := Localization.lift (W B).Q (Localization.inverts (W B).Q (W B)) (W L).Q
  have e : (W L).Q ⋙ F ≅ (W B).Q := Localization.fac _ _ _
  haveI := Localization.inverts (W L).Q (W L) f hf
  have hi : IsIso ((W B).Q.map f) := (NatIso.isIso_map_iff e f).mp (F.map_isIso _)
  exact hsat f hi
