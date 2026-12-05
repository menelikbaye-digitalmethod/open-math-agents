import OMAStatements.S_oeis_a342358

-- Reduction oeis-a342358.R1 of A342358: Balanced numbers (A020492) that are also arithmetic numbers (A003601) and harmonic numbers (A001599).
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here, for odd m > 1 with phi(m) | sigma(m), tau(m) | sigma(m), sigma(m) | m * tau(m):
-- * m is not a perfect square: for odd square m every sigma(p^(2e)) is a sum of 2e + 1 odd terms,
--   so sigma(m) is odd, while phi(m) is even (m > 2) and divides sigma(m).
-- * m is not a prime power: sigma(p^a) is coprime to p and exceeds a + 1 = tau(p^a), so it cannot
--   divide p^a * tau(p^a) (Ore's prime power case).
-- * m is not squarefree: let p be the least prime factor and m = p * m'. For squarefree odd m',
--   tau(m') | sigma(m') (each prime q gives 2 | q + 1). Writing p + 1 = 2u, the harmonic condition
--   gives u | m, but 2 <= u < p, so u has a prime factor below the least prime factor of m.
-- Left open: odd m that are not squarefree, not squares and not prime powers, split by whether m
-- has exactly two or at least three distinct prime factors.

namespace OMA.R_oeis_a342358_R1

open ArithmeticFunction Finset

open scoped sigma

/-- No odd term with exactly two distinct prime factors that is neither squarefree nor a square. -/
def H1 : Prop :=
  ∀ m : ℕ, OMA.S_oeis_a342358.IsTerm m → Odd m → m.primeFactors.card = 2 →
    ¬ Squarefree m → ¬ IsSquare m → False

/-- No odd term with at least three distinct prime factors that is neither squarefree nor a
square. -/
def H2 : Prop :=
  ∀ m : ℕ, OMA.S_oeis_a342358.IsTerm m → Odd m → 3 ≤ m.primeFactors.card →
    ¬ Squarefree m → ¬ IsSquare m → False

lemma sigma_eq (m : ℕ) : OMA.S_oeis_a342358.sigma m = σ 1 m := by
  rw [sigma_one_apply]
  rfl

lemma tau_eq (m : ℕ) : OMA.S_oeis_a342358.tau m = σ 0 m := by
  rw [sigma_zero_apply]
  rfl

/-- No prime power `p ^ (b + 1)` is harmonic. -/
lemma pp_not (p b : ℕ) (hp : p.Prime) :
    ¬ σ 1 (p ^ (b + 1)) ∣ p ^ (b + 1) * σ 0 (p ^ (b + 1)) := by
  intro h
  rw [sigma_one_apply_prime_pow hp, sigma_zero_apply_prime_pow hp] at h
  have h1 : ∑ i ∈ Finset.range (b + 1 + 1), p ^ i
      = (∑ i ∈ Finset.range (b + 1), p ^ (i + 1)) + 1 := by
    rw [Finset.sum_range_succ', pow_zero]
  have h2 : ∑ i ∈ Finset.range (b + 1), p ^ (i + 1)
      = (∑ i ∈ Finset.range b, p ^ (i + 1)) + p ^ (b + 1) := Finset.sum_range_succ _ _
  have hdvd : p ∣ ∑ i ∈ Finset.range (b + 1), p ^ (i + 1) :=
    Finset.dvd_sum (fun i _ => dvd_pow_self p (Nat.succ_ne_zero i))
  have hcop : Nat.Coprime (∑ i ∈ Finset.range (b + 1 + 1), p ^ i) (p ^ (b + 1)) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp, h1]
    intro h3
    have h4 : p ∣ 1 := (Nat.dvd_add_right hdvd).mp h3
    exact hp.one_lt.ne' (Nat.dvd_one.mp h4)
  have h4 : ∑ i ∈ Finset.range (b + 1 + 1), p ^ i ∣ b + 1 + 1 :=
    hcop.dvd_of_dvd_mul_left h
  have h5 := Nat.le_of_dvd (by omega) h4
  have h6 : b + 1 < 2 ^ (b + 1) := Nat.lt_two_pow_self
  have h7 : 2 ^ (b + 1) ≤ p ^ (b + 1) := Nat.pow_le_pow_left hp.two_le _
  omega

/-- A geometric sum with odd ratio has the parity of its number of terms. -/
lemma geom_mod_two (p : ℕ) (hp : Odd p) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 2 = n % 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    have h : p ^ n % 2 = 1 := Nat.odd_iff.mp hp.pow
    rw [h]
    omega

/-- An odd square has odd `sigma`. -/
lemma sigma_odd_of_square (m : ℕ) (hm : Odd m) (hsq : IsSquare m) : Odd (σ 1 m) := by
  obtain ⟨r, rfl⟩ := hsq
  have hm0 : r * r ≠ 0 := by
    rintro h
    rw [h] at hm
    exact Nat.not_odd_zero hm
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hm0 (by simp)
  rw [IsMultiplicative.multiplicative_factorization (σ 1) isMultiplicative_sigma hm0,
    Finsupp.prod]
  apply Finset.prod_induction _ (fun x => Odd x) (fun a b ha hb => ha.mul hb) odd_one
  intro p hp
  have hp' : p ∈ (r * r).primeFactors := by rwa [Nat.support_factorization] at hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp'
  have hpo : Odd p := hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp')
  have hf : (r * r).factorization p = r.factorization p + r.factorization p := by
    rw [Nat.factorization_mul hr0 hr0, Finsupp.add_apply]
  rw [sigma_one_apply_prime_pow hpp, Nat.odd_iff, geom_mod_two p hpo, hf]
  omega

/-- For squarefree odd `n`, `tau(n)` divides `sigma(n)`. -/
lemma tau_dvd_sigma_sqfree (n : ℕ) (hn : Squarefree n) (ho : Odd n) : σ 0 n ∣ σ 1 n := by
  have hn0 : n ≠ 0 := hn.ne_zero
  rw [IsMultiplicative.multiplicative_factorization (σ 0) isMultiplicative_sigma hn0,
    IsMultiplicative.multiplicative_factorization (σ 1) isMultiplicative_sigma hn0,
    Finsupp.prod, Finsupp.prod]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  have hp' : p ∈ n.primeFactors := by rwa [Nat.support_factorization] at hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp'
  have hpo : p % 2 = 1 := Nat.odd_iff.mp (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp'))
  have hk1 : n.factorization p ≤ 1 := hn.natFactorization_le_one p
  have hk0 : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  have hk : n.factorization p = 1 := by omega
  rw [hk, sigma_zero_apply_prime_pow hpp, sigma_one_apply_prime_pow hpp, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one]
  exact Nat.dvd_of_mod_eq_zero (by omega)

/-- No squarefree odd `m > 1` is harmonic. -/
lemma sqfree_case (m : ℕ) (hm : Odd m) (h1 : m ≠ 1) (hsq : Squarefree m)
    (hh : σ 1 m ∣ m * σ 0 m) : False := by
  obtain ⟨p, hpdef⟩ : ∃ p, p = m.minFac := ⟨_, rfl⟩
  have hpp : p.Prime := hpdef ▸ Nat.minFac_prime h1
  have hpdvd : p ∣ m := hpdef ▸ Nat.minFac_dvd m
  have hpo : Odd p := hm.of_dvd_nat hpdvd
  obtain ⟨m', hm'⟩ := hpdvd
  have hcop : Nat.Coprime p m' := by
    rw [Nat.Prime.coprime_iff_not_dvd hpp]
    rintro ⟨c, hc⟩
    have h2 : p * p ∣ m := ⟨c, by rw [hm', hc]; ring⟩
    exact hpp.one_lt.ne' (Nat.isUnit_iff.mp (hsq _ h2))
  have hsq' : Squarefree m' := hsq.squarefree_of_dvd ⟨p, by rw [hm']; ring⟩
  have ho' : Odd m' := hm.of_dvd_nat ⟨p, by rw [hm']; ring⟩
  have hm'0 : m' ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hm'
    rw [hm'] at hm
    exact Nat.not_odd_zero hm
  obtain ⟨t, ht⟩ := tau_dvd_sigma_sqfree m' hsq' ho'
  have hs1 : σ 1 p = p + 1 := by
    rw [sigma_one_apply, Nat.Prime.sum_divisors hpp]
  have hs0 : σ 0 p = 2 := by
    have h := sigma_zero_apply_prime_pow (i := 1) hpp
    rwa [pow_one] at h
  have hτ : 0 < σ 0 m' := sigma_pos 0 m' hm'0
  have hpo2 := Nat.odd_iff.mp hpo
  have hp2 := hpp.two_le
  obtain ⟨u, hu⟩ : ∃ u, p + 1 = 2 * u := ⟨(p + 1) / 2, by omega⟩
  have hh2 : σ 1 (p * m') ∣ p * m' * σ 0 (p * m') := by
    rw [← hm']
    exact hh
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop,
    isMultiplicative_sigma.map_mul_of_coprime hcop, hs1, hs0, ht, hu] at hh2
  have e1 : 2 * u * (σ 0 m' * t) = (u * t) * (2 * σ 0 m') := by ring
  rw [e1] at hh2
  have hdiv : u * t ∣ p * m' := Nat.dvd_of_mul_dvd_mul_right (by omega) hh2
  have hu_dvd : u ∣ m := by
    rw [hm']
    exact dvd_trans (dvd_mul_right u t) hdiv
  have hu2 : 2 ≤ u := by omega
  have hq := Nat.minFac_le_of_dvd hu2 hu_dvd
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a342358.main := by
  intro h1 h2 m hm ho
  have hT := hm
  obtain ⟨hm1, hphi, -, hh⟩ := hm
  rw [sigma_eq] at hphi
  rw [sigma_eq, tau_eq] at hh
  by_contra hne
  have hm3 : 2 < m := by
    have := Nat.odd_iff.mp ho
    omega
  by_cases hsq : IsSquare m
  · have hs := sigma_odd_of_square m ho hsq
    have he : Even (σ 1 m) :=
      even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp (Nat.totient_even hm3)) hphi)
    exact (Nat.not_even_iff_odd.mpr hs) he
  by_cases hsf : Squarefree m
  · exact sqfree_case m ho hne hsf hh
  rcases Nat.lt_or_ge m.primeFactors.card 2 with hc | hc
  · rcases Nat.lt_or_ge m.primeFactors.card 1 with hc0 | hc1
    · have he : m.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [Nat.primeFactors_eq_empty] at he
      omega
    · have hpp : IsPrimePow m := isPrimePow_iff_card_primeFactors_eq_one.mpr (by omega)
      obtain ⟨p, j, hp, hj, rfl⟩ := (isPrimePow_nat_iff m).1 hpp
      obtain ⟨b, rfl⟩ : ∃ b, j = b + 1 := ⟨j - 1, by omega⟩
      exact pp_not p b hp hh
  · rcases Nat.lt_or_ge m.primeFactors.card 3 with hc2 | hc3
    · exact h1 m hT ho (by omega) hsf hsq
    · exact h2 m hT ho hc3 hsf hsq

end OMA.R_oeis_a342358_R1
