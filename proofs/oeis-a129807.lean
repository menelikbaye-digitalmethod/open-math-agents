import OMAStatements.S_oeis_a129807

open OMA.S_oeis_a129807 in
theorem OMA.solution : type_of% @OMA.S_oeis_a129807.main := by
  intro p
  unfold IsTerm InA061241 InA061238
  by_cases hp : p.Prime
  · have h := hp.eq_two_or_odd
    simp only [hp, true_and]
    omega
  · simp [hp]
