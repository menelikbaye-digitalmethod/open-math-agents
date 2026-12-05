import OMAStatements.S_oeis_a158509

open Nat

theorem OMA.solution : type_of% @OMA.S_oeis_a158509.main := by
  rintro (_|_|j) _ ⟨m, _⟩ _ <;> simp [S_oeis_a158509.prime] at *
  have hQ := prime_nth_prime (j+1)
  have hR := prime_nth_prime (j+1+1)
  have h := nth_strictMono (p := Nat.Prime) infinite_setOfPred_prime
  have := h j.lt_add_one
  have := h (j+1).lt_add_one
  have := hR.eq_two_or_odd
  have := hR.eq_one_or_self_of_dvd 5
  have := (prime_nth_prime j).eq_one_or_self_of_dvd 5
  have := hQ.eq_two_or_odd
  have := hQ.eq_one_or_self_of_dvd 5
  have := mul_mod m m 20
  have : m % 20 < 20 := by omega
  by_cases m * m = nth Nat.Prime (j+1) + 1 <;> interval_cases m % 20 <;> omega
