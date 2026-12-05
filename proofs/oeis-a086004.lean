import OMAStatements.S_oeis_a086004

open OMA.S_oeis_a086004

theorem OMA.solution : type_of% @OMA.S_oeis_a086004.main := by
  rintro p hp ⟨h, hh⟩
  have e := Nat.mod_add_div p (10 ^ h)
  rw [show p + _ = (10 ^ h + 1) * (p % 10 ^ h + p / 10 ^ h) by
    simp [rot, hh, ← two_mul, ← Nat.sub_one_mul, Nat.mod_one]; linarith]
  exact Nat.not_prime_mul (by simp) fun s => by
    rcases Nat.add_eq_one_iff.1 s with c | c <;> simp_all [hp.pow_eq_iff] <;> norm_num [← e] at hp
