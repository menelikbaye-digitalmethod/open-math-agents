import OMAStatements.S_mo_426239
import Mathlib

open OMA.S_mo_426239

theorem OMA.solution : type_of% @OMA.S_mo_426239.main := by
  refine ⟨![false, false, false, true], ![false, false, false, true],
    ![false, false, true, true], ![false, true, false, true],
    fun _ => false, fun _ => false, fun _ => false, fun _ => false, ?_⟩
  dsimp only
  unfold chain countEvent
  decide +kernel
