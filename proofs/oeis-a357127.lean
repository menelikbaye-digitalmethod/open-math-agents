import OMAStatements.S_oeis_a357127

-- The merged disproof by @agchua gives counterexamples to the second claim.
open OMA.S_oeis_a357127 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a357127.main) := by
  intro h
  have h16 : a 16 = 1 := by unfold a A081257; decide +kernel
  have h18 : a 18 = 1 := by unfold a A081257; decide +kernel
  have impossible := (h.2 16 18 (by decide) (by decide) (by decide) (h16.trans h18.symm)).2
  norm_num at impossible
