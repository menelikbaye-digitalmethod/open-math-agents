import OMAReductions.R_oeis_a057368_R1_H1_R1
import Mathlib


/-! Each `n ≤ 3000` is settled by an explicit witness; primality is checked by `norm_num`. -/

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a057368_R1_H1_R1.H1 := by
  intro n h0 h1 hN
  interval_cases n
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨35, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨23, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨23, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨47, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨31, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨45, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨23, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨23, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨37, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨21, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨41, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨37, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨27, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨23, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨41, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨23, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨29, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨21, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨23, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨29, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨29, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨23, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨21, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨23, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨37, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨23, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨31, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨27, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨35, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨31, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨23, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨21, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨27, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨29, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨55, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨43, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨47, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨45, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨29, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨31, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨37, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨37, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨23, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨31, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨31, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨29, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨35, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨23, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨37, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨35, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨31, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨23, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨21, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨35, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨31, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨23, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨37, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨29, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨37, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨23, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨29, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨35, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨51, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨23, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨29, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨37, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨27, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨21, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨51, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨21, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨29, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨71, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨35, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨67, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨35, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨31, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨37, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨27, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨23, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨29, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨23, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨37, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨29, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨21, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨43, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨21, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨31, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨47, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨29, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨43, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨23, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨71, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨23, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨29, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨45, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨23, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨29, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨29, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨35, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨31, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨55, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨29, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨55, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨23, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨29, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨21, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨23, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨55, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨35, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨29, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨49, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨23, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨77, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨43, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨43, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨37, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨33, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨35, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨29, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨23, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨29, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨33, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨27, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨35, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨23, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨29, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨37, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨31, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨23, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨33, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨21, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨41, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨41, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨29, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; revert h0; decide
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
