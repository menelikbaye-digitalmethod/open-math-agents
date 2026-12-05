import OMAReductions.R_Erdos1154_erdos_1154_parts_ii_R2
import Mathlib

/-! Monotonicity of Hausdorff dimension under inclusion (`dimH_mono`). -/

theorem OMA.solution : OMA.R_Erdos1154_erdos_1154_parts_ii_R2.H3 :=
  fun _ _ h => dimH_mono h
