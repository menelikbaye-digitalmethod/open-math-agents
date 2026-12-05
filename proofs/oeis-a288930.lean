import OMAStatements.S_oeis_a288930
open OMA.S_oeis_a288930
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288930.main) := fun h => by
  have := (h.2 2 (by decide)).2
  rw [a, show 2 - 1 = Nat.count (W · = 0) 2 by decide +kernel, Nat.nth_count (p := (W · = 0)) rfl] at this
  norm_num at this
