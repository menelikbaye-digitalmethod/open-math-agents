import OMAStatements.S_mo_86151
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_86151.main := by
  refine ⟨?_, ?_⟩
  · intro B _ M mem
    refine le_antisymm (iSup_le fun r => ?_) bot_le
    refine (iInf_le _ r).trans ?_
    simp [himp_eq]
  · refine ⟨Unit, fun _ _ => 1 / 2, fun _ _ => ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num
