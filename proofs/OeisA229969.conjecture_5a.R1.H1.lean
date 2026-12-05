import OMAReductions.R_OeisA229969_conjecture_5a_R1
import Mathlib

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_OeisA229969_conjecture_5a_R1.H1 := by
  intro n _ _
  refine (?_ : ∃ x y, _).elim fun x h => h.elim fun y h => ⟨x, y, n - x - y, h⟩
  interval_cases n <;> first
    | refine ⟨2, 2, ?_⟩ <;> norm_num <;> done
    | refine ⟨6, 42, ?_⟩ <;> norm_num <;> done
    | refine ⟨2, 42, ?_⟩ <;> norm_num <;> done
    | refine ⟨10, 24, ?_⟩ <;> norm_num <;> done
    | refine ⟨6, 12, ?_⟩ <;> norm_num <;> done
    | refine ⟨6, 30, ?_⟩ <;> norm_num <;> done
    | refine ⟨6, 60, ?_⟩ <;> norm_num <;> done
    | refine ⟨2, 30, ?_⟩ <;> norm_num <;> done
    | refine ⟨2, 156, ?_⟩ <;> norm_num <;> done
    | refine ⟨10, 42, ?_⟩ <;> norm_num <;> done
    | refine ⟨6, 138, ?_⟩ <;> norm_num <;> done
    | refine ⟨2, 12, ?_⟩ <;> norm_num <;> done
    | refine ⟨10, 234, ?_⟩ <;> norm_num <;> done
    | refine ⟨6, 312, ?_⟩ <;> norm_num <;> done
    | refine ⟨2, 180, ?_⟩ <;> norm_num <;> done
    | refine ⟨6, 162, ?_⟩ <;> norm_num <;> done
    | refine ⟨10, 204, ?_⟩ <;> norm_num <;> done
    | refine ⟨6, 240, ?_⟩ <;> norm_num <;> done
    | refine ⟨6, 99, ?_⟩ <;> norm_num <;> done
    | refine ⟨2, 120, ?_⟩ <;> norm_num <;> done
    | refine ⟨6, 642, ?_⟩ <;> norm_num <;> done
    | refine ⟨6, 8, ?_⟩ <;> norm_num <;> done
    | refine ⟨6, 480, ?_⟩ <;> norm_num <;> done
    | refine ⟨6, 78, ?_⟩ <;> norm_num <;> done
    | refine ⟨2, 66, ?_⟩ <;> norm_num <;> done
    | refine ⟨2, 282, ?_⟩ <;> norm_num <;> done
    | refine ⟨10, 3, ?_⟩ <;> norm_num <;> done
    | refine ⟨6, 33, ?_⟩ <;> norm_num <;> done
    | refine ⟨2, 4, ?_⟩ <;> norm_num <;> done
    | refine ⟨6, 124, ?_⟩ <;> norm_num <;> done
