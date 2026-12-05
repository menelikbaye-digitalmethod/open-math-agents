import OMAReductions.R_oeis_a230037_R1

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a230037_R1.H1 := by
  intro n _ _
  refine (?_ : ∃ x y, _).elim fun x h => h.elim fun y h => ⟨x, y, n - x - y, h⟩
  interval_cases n <;> first
    | refine ⟨1, 1, ?_⟩ <;> norm_num <;> done
    | refine ⟨1, 2, ?_⟩ <;> norm_num <;> done
    | refine ⟨1, 5, ?_⟩ <;> norm_num <;> done
    | refine ⟨5, 5, ?_⟩ <;> norm_num <;> done
    | refine ⟨1, 58, ?_⟩ <;> norm_num <;> done
    | refine ⟨10, 17, ?_⟩ <;> norm_num <;> done
    | refine ⟨1, 17, ?_⟩ <;> norm_num <;> done
    | refine ⟨1, 10, ?_⟩ <;> norm_num <;> done
    | refine ⟨1, 18, ?_⟩ <;> norm_num <;> done
    | refine ⟨1, 12, ?_⟩ <;> norm_num <;> done
    | refine ⟨17, 25, ?_⟩ <;> norm_num <;> done
    | refine ⟨23, 40, ?_⟩ <;> norm_num <;> done
    | refine ⟨1, 33, ?_⟩ <;> norm_num <;> done
    | refine ⟨5, 110, ?_⟩ <;> norm_num <;> done
    | refine ⟨1, 30, ?_⟩ <;> norm_num <;> done
    | refine ⟨7, 25, ?_⟩ <;> norm_num <;> done
    | refine ⟨1, 70, ?_⟩ <;> norm_num <;> done
    | refine ⟨25, 137, ?_⟩ <;> norm_num <;> done
    | refine ⟨25, 70, ?_⟩ <;> norm_num <;> done
    | refine ⟨33, 135, ?_⟩ <;> norm_num <;> done
    | refine ⟨7, 10, ?_⟩ <;> norm_num <;> done
    | refine ⟨1, 3, ?_⟩ <;> norm_num <;> done
    | refine ⟨25, 32, ?_⟩ <;> norm_num <;> done
    | refine ⟨10, 137, ?_⟩ <;> norm_num <;> done
    | refine ⟨1, 147, ?_⟩ <;> norm_num <;> done
