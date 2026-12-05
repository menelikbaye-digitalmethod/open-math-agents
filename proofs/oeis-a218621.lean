import OMAStatements.S_oeis_a218621

open OMA.S_oeis_a218621 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a218621.main) := fun H => by
  have ha : IsA 243 9 := ⟨⟨by decide, 22, by norm_num [val]⟩, fun e he => by
    obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (show e ∣ 3^5 from he.1)
    interval_cases k <;> norm_num [val]⟩
  exact (by decide : ¬ Nat.Prime 9) ((H 243 9 (by decide) ha).2.1 (by decide +kernel)).1.2.2
