import OMAStatements.S_mo_381004

/-!
A finite computation: there are `14` admissible `3`-subsets of a `6`-element set (the `20` subsets
minus the `6` cyclic intervals), and among the `14 * 13` ordered pairs of distinct ones exactly
`108` are weakly separated. The kernel evaluates the decidable count.
-/

theorem OMA.solution : type_of% @OMA.S_mo_381004.main := by
  decide +kernel
