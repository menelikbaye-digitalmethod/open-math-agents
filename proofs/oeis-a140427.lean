import OMAStatements.S_oeis_a140427
open OMA.S_oeis_a140427 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a140427.main := ⟨23, by decide +kernel, fun n => by
  induction n using kappa.induct <;> try decide +kernel
  rename_i n ih
  change kappa (n + 8) = ∑ i ∈ range (n + 8), digit 23 i
  rw [kappa, ih, Nat.add_comm n 8, sum_range_add, show ∑ i ∈ range 8, digit 23 i = 4 by decide +kernel]
  simp [digit, Nat.add_mod, add_comm]⟩
