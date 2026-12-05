import OMAStatements.S_oeis_a052130

-- Original m=n=2 counterexample: @Genbox; also used in @Deldor14's pending PR #14018.
-- N(2,2)=1, whereas N(3,2)=4 counts the primes 2,3,5,7.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a052130.main) := by
  intro h
  have e := (h 2 2 (by decide) (by decide)).2 (by decide) 3 (by decide)
  revert e
  decide +kernel
