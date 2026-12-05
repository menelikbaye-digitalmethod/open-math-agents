import OMAStatements.S_mo_266031

open OMA.S_mo_266031 in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_266031.main := by
  decide +kernel
