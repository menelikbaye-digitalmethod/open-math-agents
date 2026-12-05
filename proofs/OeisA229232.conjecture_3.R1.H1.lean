import OMAReductions.R_OeisA229232_conjecture_3_R1

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA229232_conjecture_3_R1.H1 := by
  intro n hn hne hN
  interval_cases n
  exacts [⟨Equiv.ofBijective ![0] (by decide), by decide +revert⟩,
    ⟨Equiv.ofBijective ![0, 1] (by decide), by decide +revert⟩,
    ⟨Equiv.ofBijective ![0, 1, 2] (by decide), by decide +revert⟩,
    absurd rfl hne,
    ⟨Equiv.ofBijective ![0, 1, 3, 4, 2] (by decide), by decide +revert⟩,
    ⟨Equiv.ofBijective ![0, 1, 3, 4, 5, 2] (by decide), by decide +revert⟩,
    ⟨Equiv.ofBijective ![0, 5, 2, 6, 1, 3, 4] (by decide), by decide +revert⟩,
    ⟨Equiv.ofBijective ![0, 7, 5, 2, 6, 1, 3, 4] (by decide), by decide +revert⟩,
    ⟨Equiv.ofBijective ![0, 7, 5, 2, 1, 3, 4, 6, 8] (by decide), by decide +revert⟩,
    ⟨Equiv.ofBijective ![0, 7, 5, 2, 9, 1, 3, 4, 6, 8] (by decide), by decide +revert⟩,
    ⟨Equiv.ofBijective ![0, 7, 5, 4, 3, 10, 2, 9, 1, 6, 8] (by decide), by decide +revert⟩,
    ⟨Equiv.ofBijective ![0, 7, 11, 3, 10, 8, 5, 4, 6, 1, 9, 2] (by decide), by decide +revert⟩,
    ⟨Equiv.ofBijective ![0, 7, 6, 1, 3, 10, 8, 9, 11, 12, 5, 4, 2] (by decide), by decide +revert⟩,
    ⟨Equiv.ofBijective ![0, 7, 5, 12, 11, 13, 3, 10, 8, 6, 1, 9, 4, 2] (by decide), by decide +revert⟩,
    ⟨Equiv.ofBijective ![0, 7, 11, 12, 5, 4, 3, 10, 8, 9, 13, 6, 2, 1, 14] (by decide), by decide +revert⟩,
    ⟨Equiv.ofBijective ![0, 7, 15, 10, 3, 11, 12, 1, 9, 13, 6, 4, 14, 8, 5, 2] (by decide), by decide +revert⟩]
