import OMAStatements.S_oeis_a284928

open OMA.S_oeis_a284928

theorem OMA.solution : type_of% @OMA.S_oeis_a284928.main := by
  constructor
  · intro k hk
    have hempty : ¬ ∃ p q, PairAt k p q := by
      rintro ⟨p, q, hp, hq, h⟩
      have hp2 := hp.two_le
      have hq2 := hq.two_le
      omega
    exact ⟨hempty, fun p q h => (hempty ⟨p, q, h⟩).elim⟩
  · intro hg k hk
    exact hg (2*k) hk ⟨k, by omega⟩
