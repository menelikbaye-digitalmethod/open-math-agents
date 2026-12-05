import OMAStatements.S_oeis_a253632

/- K. D. Bajpai, OEIS A253632 (2015); statement by ishaanko, PR 60503.
The fast-solve scout supplied the counterexample d = 6, p = 5. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a253632.main) := by
  intro h
  apply h.2 6 (by decide) (by decide)
  refine ⟨5, by decide, by decide, by decide, ?_⟩
  intro k hk
  interval_cases k <;> norm_num
