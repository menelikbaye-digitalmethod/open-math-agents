import OMAStatements.S_oeis_a054271

-- m = 36 fails: p^2 - 36 = (p + 6) * (p - 6) is composite once p >= 8, so only p <= 7 can occur.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a054271.main) := fun h =>
  h 36 (by norm_num) (by decide) (by norm_num) ((Set.finite_le_nat 7).subset fun p ⟨_, _, hp, _⟩ => by
    rw [show 36 = 6 ^ 2 by rfl, Nat.sq_sub_sq] at hp
    exact Nat.le_of_not_lt fun _ => Nat.not_prime_mul (by omega) (by omega) hp)

