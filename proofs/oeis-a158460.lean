import OMAStatements.S_oeis_a158460

open OMA.S_oeis_a158460

lemma L (i : ℕ) : prime i = 2 ∨ prime i = 5 ∨ prime i % 2 = 1 ∧ prime i % 5 > 0 := by
  have := (Nat.prime_nth_prime (i - 1)).eq_one_or_self_of_dvd 2
  have := (Nat.prime_nth_prime (i - 1)).eq_one_or_self_of_dvd 5
  unfold prime
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a158460.main := by
  intro k _ ⟨s, _⟩ _
  have m := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have : prime (k - 1) < prime k := m (by omega)
  have : prime k < prime (k + 1) := m (by omega)
  have := L (k - 1)
  have := L k
  have := L (k + 1)
  have := Nat.pow_mod s 2 20
  have : s % 20 < 20 := by omega
  have : prime (k - 1) % 20 = 11 := by interval_cases s % 20 <;> omega
  have : prime k = prime (k - 1) + 2 := by omega
  omega
