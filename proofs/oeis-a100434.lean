import OMAStatements.S_oeis_a100434
open OMA.S_oeis_a100434 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a100434.main) := by
  exact fun h => absurd ((h 0).2.2) (by decide)
