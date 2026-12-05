import OMAStatements.S_oeis_a086551

-- Original n=2 counterexample: @3e3dev.
-- The admissible witness 2 gives a(2) ≤ 2, which already contradicts primality of a(2)-1.
open OMA.S_oeis_a086551 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a086551.main) := by
  intro h
  have upper : a 2 ≤ 2 := Nat.sInf_le (by decide)
  have := (h 2 (by decide)).2.two_le
  omega
