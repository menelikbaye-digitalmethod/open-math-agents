import OMAStatements.S_oeis_a102239

-- Shorter proof: @midnitefox.
open OMA.S_oeis_a102239

theorem OMA.solution : type_of% @OMA.S_oeis_a102239.main := by
  have hs : ∀ n, s (n + 1) = 5 * s n + 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [s, Finset.sum_range_succ, pow_succ] at *
      omega
  intro n
  simp only [a, hs]
  grind
