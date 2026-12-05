import OMAStatements.S_oeis_a098016

theorem OMA.solution : type_of% @OMA.S_oeis_a098016.main := by
  rintro n ⟨q, hq, h⟩
  have : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n + 1) := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).2 n.lt_succ_self
  have := Nat.le_nth_of_lt_nth_succ (by omega : q < Nat.nth Nat.Prime (n + 1)) hq
  omega
