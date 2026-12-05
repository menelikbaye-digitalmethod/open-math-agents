import OMAStatements.S_oeis_a174350

-- Both successive primes are odd (each is 2 or odd, and both exceed nth 0 = 2), so omega handles the halving.
open OMA.S_oeis_a174350 Nat in
theorem OMA.solution : type_of% @OMA.S_oeis_a174350.main := by
  rintro (_|_|j) h <;> try omega
  simp [prime, row]
  have hm := nth_strictMono (p := Nat.Prime) infinite_setOfPred_prime
  have := nth_prime_zero_eq_two ▸ hm j.add_one_pos
  have := hm (lt_add_one (j+1))
  have o := fun k => (prime_nth_prime k).eq_two_or_odd
  have := o (j+1)
  have := o (j+1+1)
  exact ⟨by omega, by convert prime_nth_prime (j+1+1) using 2; omega, fun q h1 h2 hq => by have := le_nth_of_lt_nth_succ (k := j+1) (by omega) hq; omega⟩
