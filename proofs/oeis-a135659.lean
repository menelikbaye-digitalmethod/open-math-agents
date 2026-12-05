import OMAStatements.S_oeis_a135659

theorem OMA.solution : type_of% @OMA.S_oeis_a135659.main := by
  rintro m h ⟨_ | _ | _ | n, e⟩ g <;> use m / 24 <;> show _ = _ + 7 <;>
    grind [Nat.prime_three.dvd_of_dvd_pow, @Nat.dvd_prime _ 3 h]
