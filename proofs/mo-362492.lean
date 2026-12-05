import OMAStatements.S_mo_362492

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_362492 Finset

private theorem factor_mod (n p : ℕ) (hp : p.Prime) : factor n p % p = 1 := by
  rw [factor, sum_range_succ']
  simp [pow_succ, ← Finset.sum_mul, Nat.add_mod, Nat.mod_eq_of_lt hp.one_lt]

theorem OMA.solution : type_of% @OMA.S_mo_362492.main := by
  classical
  intro n _ hn
  have hpos := hn.2
  have prod_eq : (∏ p ∈ n.primeFactors, factor n p) = 2*n :=
    (Nat.sum_divisors hpos.ne').symm.trans ((Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mp hn)
  have full : n.primeFactors.card ∈ feasibleSizes n := by
    refine ⟨n.primeFactors, Subset.rfl, rfl, ?_⟩
    rw [prod_eq]
    exact (Nat.prod_primeFactors_dvd n).trans (dvd_mul_left _ _)
  have existsSize : ∃ k, k ∈ feasibleSizes n := ⟨_, full⟩
  let k := Nat.find existsSize
  have hk : IsLeast (feasibleSizes n) k := ⟨Nat.find_spec existsSize, fun _ => Nat.find_min' existsSize⟩
  refine ⟨k, hk, ?_, hk.2 full⟩
  obtain ⟨S, hsub, hcard, hdiv⟩ := hk.1
  rw [← hcard]
  have divides (p) (hp : p ∈ n.primeFactors) : p ∣ ∏ q ∈ S, factor n q :=
    (Finset.dvd_prod_of_mem (fun q => q) hp).trans hdiv
  by_contra! hsmall
  rcases Nat.lt_or_eq_of_le (show S.card ≤ 1 by omega) with hz | ho
  · have hs : S = ∅ := card_eq_zero.mp (by omega)
    have hn1 : n ≠ 1 := by rintro rfl; simp [Nat.Perfect] at hn
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
    have hd := divides p (Nat.mem_primeFactors.mpr ⟨hp, hpn, hpos.ne'⟩)
    exact hp.not_dvd_one (by simpa [hs] using hd)
  · obtain ⟨p, hs⟩ := Finset.card_eq_one.mp ho
    have hmem : p ∈ S := by simp [hs]
    have hp := Nat.prime_of_mem_primeFactors (hsub hmem)
    have hd : p ∣ factor n p := by simpa [hs] using divides p (hsub hmem)
    have := Nat.mod_eq_zero_of_dvd hd
    rw [factor_mod n p hp] at this
    contradiction
