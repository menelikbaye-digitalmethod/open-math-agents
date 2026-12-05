import OMAStatements.S_oeis_a089268

open OMA.S_oeis_a089268 in
theorem OMA.solution : type_of% @OMA.S_oeis_a089268.main := by
  intro g m
  constructor
  · rintro ⟨o, s, -, c⟩
    refine ⟨s, fun ⟨p, q, hp, hq, e⟩ => c ?_⟩
    subst e
    rcases hp.eq_two_or_odd' with rfl | a
    · simpa using hq
    rcases hq.eq_two_or_odd' with rfl | b
    · simpa using hp
    exact absurd o (Nat.not_odd_iff_even.2 (a.add_odd b))
  · rintro ⟨⟨p, q, hp, hq, rfl⟩, n⟩
    have := Nat.mul_le_mul hp.two_le hq.two_le
    exact ⟨Nat.not_even_iff_odd.1 fun h => n (g _ h (by omega)), ⟨p, q, hp, hq, rfl⟩, by omega, fun h => n ⟨2, _, Nat.prime_two, h, by omega⟩⟩
