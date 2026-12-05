import OMAStatements.S_mo_469167
import Mathlib

instance OMA.capDecidable : DecidablePred OMA.S_mo_469167.IsCap := fun S => by
  unfold OMA.S_mo_469167.IsCap
  infer_instance

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem OMA.solution : type_of% @OMA.S_mo_469167.main := by
  refine ⟨?_, ?_⟩
  · decide +kernel
  · decide +kernel
