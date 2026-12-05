import OMAStatements.S_mo_501760

-- The original Lean refutation by @marcusbuffett (#58974) uses this MathOverflow counterexample.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_501760.main) := by
  intro h
  refine (fun ⟨s, a, b, c, d, e⟩ => ?_) (h 4 (by decide) ![1, 1, 2, 3] ![2, 1, 3, 1]
    ![3, 1, 2, 1] ![1, 1, 3, 2] ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  all_goals try decide +kernel
  revert e
  cases s <;> cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel
