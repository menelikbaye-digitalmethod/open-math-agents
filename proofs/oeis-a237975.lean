import OMAStatements.S_oeis_a237975

open OMA.S_oeis_a237975

theorem OMA.solution : type_of% @OMA.S_oeis_a237975.main := by
  classical
  intro h n hn
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (h.1 n hn)
  unfold squareMultipliers at hk
  obtain ⟨hk, m, hm⟩ := Finset.mem_filter.mp hk
  have hex : ∃ r, candidate n r :=
    ⟨m, k, hk, by simpa [pow_two] using hm⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun _ hr => Nat.find_min' hex hr⟩
