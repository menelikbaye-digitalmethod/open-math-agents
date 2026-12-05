import OMAStatements.S_oeis_a117098

open OMA.S_oeis_a117098

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a117098.main) := by
  intro h
  obtain ⟨K, hK⟩ := h.2.1 1 (by decide)
  obtain ⟨p, hKp, hp⟩ := Nat.exists_infinite_primes K
  have hp_next : nextPrime p = p :=
    le_antisymm (Nat.find_min' (H := Nat.exists_infinite_primes p) ⟨le_rfl, hp⟩)
      (Nat.find_spec (Nat.exists_infinite_primes p)).1
  have h1_next : nextPrime 1 = 2 :=
    le_antisymm
      (Nat.find_min' (H := Nat.exists_infinite_primes 1) ⟨by decide, Nat.prime_two⟩)
      (Nat.find_spec (Nat.exists_infinite_primes 1)).2.two_le
  have hmem : 1 ∈ A p := by
    change 0 < 1 ∧ nextPrime (p * 1) < nextPrime p * nextPrime 1
    rw [Nat.mul_one, hp_next, h1_next, Nat.mul_comm p]
    exact ⟨by decide, by have := hp.two_le; omega⟩
  exact (Nat.lt_irrefl 1) ((hK p hKp hp).mp hmem).1
