import OMAStatements.S_oeis_a080799

open OMA.S_oeis_a080799

theorem OMA.solution : type_of% @OMA.S_oeis_a080799.main := by
  have h22 : step 3 7 = 22 := by decide
  refine ⟨?_, ⟨3, by decide⟩, h22, ⟨13, by decide, 2, ?_⟩⟩
  · intro n _ k h
    have hnext : (step 3)^[k + 1] n = 22 := by
      rw [Function.iterate_succ_apply', h.1, h22]
    exact (by decide : (22 : ℕ) ≠ 8) (hnext.symm.trans h.2.1)
  · unfold hasTargetBlock
    decide
