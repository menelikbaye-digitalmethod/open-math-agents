import OMAStatements.S_oeis_a178984

open OMA.S_oeis_a178984

theorem OMA.solution : type_of% @OMA.S_oeis_a178984.main := fun h n _ =>
  have := Nat.add_two_le_nth_prime (n - 1)
  let ⟨p, _, hp, _, e⟩ := h _ (by omega) ((Nat.prime_nth_prime (n - 1)).odd_of_ne_two (by omega)).add_one
  ⟨Nat.sInf_mem ⟨p, hp, by simpa [primeAt, ← e]⟩, fun _ => Nat.sInf_le⟩
