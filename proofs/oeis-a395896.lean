import OMAStatements.S_oeis_a395896

open OMA.S_oeis_a395896 UniqueFactorizationMonoid Finset in
-- For even n the term m is a product of odd primes, hence odd; but one of k, k + 1 is even,
-- so 2 divides its radical, which divides m.
theorem OMA.solution : type_of% @OMA.S_oeis_a395896.main := by
  rintro _ ⟨j, rfl⟩
  have ho : Odd (squarefreeTerm (j + j)) := prod_induction _ Odd (fun _ _ => .mul) odd_one (by
    simp [← two_mul]
    exact fun t _ => (Nat.prime_nth_prime _).odd_of_ne_two (by grind [Nat.add_two_le_nth_prime]))
  have hr := fun x hx (h0 : x ≠ 0) => mt (fun h =>
    ((dvd_radical_iff_of_irreducible Nat.prime_two h0).2 h).trans hx) ho.not_two_dvd_nat
  exact card_filter_eq_zero_iff.2 fun k hk ⟨h1, h2⟩ => by
    have := hr k h1
    have := hr _ h2
    simp at hk
    omega
