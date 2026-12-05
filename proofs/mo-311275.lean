import OMAStatements.S_mo_311275
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_311275.main := by
  intro 𝕜 _ X Y _ _ _ _ _ _ T hT
  exact T.continuous_of_isClosed_graph hT
