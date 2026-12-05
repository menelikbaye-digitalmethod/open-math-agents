import OMAStatements.S_oeis_a378616
open OMA.S_oeis_a378616
-- Golfed: p-1 is a prime power iff it is a power of 2 with p prime, i.e. p is a Fermat prime.
theorem OMA.solution : type_of% @OMA.S_oeis_a378616.main := fun n hn => by
  have hp : (prime n).Prime := Nat.prime_nth_prime _
  have := hp.two_le
  rw [a, Nat.findGreatest_eq_iff, InA159611]
  refine ⟨fun ⟨_, h, _⟩ ⟨_, m, hm⟩ => h (by omega) (by rw [hm, Nat.add_sub_cancel]; exact Nat.prime_two.isPrimePow.pow (by positivity)), fun h => ⟨by omega, fun _ hq => h ⟨hn, ?_⟩, by intro k _ _; rw [show k = prime n by omega]; exact not_not.2 hp.isPrimePow⟩⟩
  obtain ⟨r, k, hr, hk, e⟩ := (isPrimePow_nat_iff _).1 hq
  have : 2 ∣ r ^ k := by
    rcases hp.eq_two_or_odd with h | h
    · aesop
    · omega
  obtain rfl := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).1 (Nat.prime_two.dvd_of_dvd_pow this)
  obtain ⟨m, rfl⟩ := Nat.pow_of_pow_add_prime one_lt_two hk.ne' (by rwa [e, Nat.sub_add_cancel (by omega)])
  grind
