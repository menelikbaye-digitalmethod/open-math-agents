import OMAStatements.S_oeis_a255972

open OMA.S_oeis_a255972

theorem OMA.solution : type_of% @OMA.S_oeis_a255972.main := by
  intro h
  have least_preimage (n : ℕ) (hn : 0 < n) : 0 < a255972 n ∧ a251604 (a255972 n) = n := by
    obtain ⟨m, hm, he⟩ := h.surjOn hn
    exact Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ a251604 m = n}) ⟨m, hm, he⟩
  intro n hn
  obtain ⟨hpos, he⟩ := least_preimage n hn
  obtain ⟨hpos', he'⟩ := least_preimage (a251604 n) (h.mapsTo hn)
  exact ⟨hpos, he, h.injOn hpos' hn he'⟩
