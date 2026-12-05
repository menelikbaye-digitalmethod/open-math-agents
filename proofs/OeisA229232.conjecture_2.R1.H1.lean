import OMAReductions.R_OeisA229232_conjecture_2_R1

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA229232_conjecture_2_R1.H1 := by
  intro n hn  hN
  interval_cases n
  exacts [⟨Equiv.ofBijective ![0, 1] (by decide), by decide +revert⟩,
    ⟨Equiv.ofBijective ![0, 1, 2] (by decide), by decide +revert⟩,
    ⟨Equiv.ofBijective ![0, 1, 2, 3] (by decide), by decide +revert⟩,
    ⟨Equiv.ofBijective ![0, 3, 2, 4, 1] (by decide), by decide +revert⟩,
    ⟨Equiv.ofBijective ![0, 3, 2, 4, 1, 5] (by decide), by decide +revert⟩,
    ⟨Equiv.ofBijective ![0, 3, 2, 4, 1, 5, 6] (by decide), by decide +revert⟩,
    ⟨Equiv.ofBijective ![0, 3, 5, 6, 2, 7, 4, 1] (by decide), by decide +revert⟩,
    ⟨Equiv.ofBijective ![0, 6, 5, 3, 8, 4, 7, 1, 2] (by decide), by decide +revert⟩,
    ⟨Equiv.ofBijective ![0, 6, 9, 3, 5, 1, 7, 4, 8, 2] (by decide), by decide +revert⟩,
    ⟨Equiv.ofBijective ![0, 6, 9, 3, 5, 10, 1, 7, 4, 8, 2] (by decide), by decide +revert⟩,
    ⟨Equiv.ofBijective ![0, 3, 9, 6, 5, 10, 4, 7, 1, 11, 2, 8] (by decide), by decide +revert⟩,
    ⟨Equiv.ofBijective ![0, 3, 12, 6, 9, 8, 10, 4, 7, 11, 2, 1, 5] (by decide), by decide +revert⟩,
    ⟨Equiv.ofBijective ![0, 3, 12, 6, 9, 11, 7, 13, 10, 1, 4, 5, 8, 2] (by decide), by decide +revert⟩,
    ⟨Equiv.ofBijective ![0, 3, 12, 6, 9, 11, 7, 13, 10, 1, 4, 5, 8, 14, 2] (by decide), by decide +revert⟩,
    ⟨Equiv.ofBijective ![0, 9, 3, 12, 6, 15, 5, 10, 13, 7, 1, 4, 8, 2, 11, 14] (by decide), by decide +revert⟩]
