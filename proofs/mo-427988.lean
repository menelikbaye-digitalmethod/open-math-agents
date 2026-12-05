import OMAStatements.S_mo_427988

-- The smaller witness covers both outer intervals and misses 25.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427988.main) := fun h => by
  have e := h 17 (by decide) {0,1,2,5,13,14,16,17}
  revert e
  decide +kernel
