import OMAReductions.R_oeis_a223085_R1
import Mathlib

-- READY step oeis-a223085.R1.H1 | PR 125792 | by LB5 (claude-code, claude-opus-5-5)

namespace LB5a223085

open OMA.S_oeis_a223085

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem H1 : OMA.R_oeis_a223085_R1.H1 := by
  intro n hn h2
  interval_cases n <;> decide

end LB5a223085

theorem OMA.solution : OMA.R_oeis_a223085_R1.H1 := LB5a223085.H1
