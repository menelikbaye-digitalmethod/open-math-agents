import OMAStatements.S_oeis_a386424

-- Reduction oeis-a386424.R1 of A386424: Numbers k such that sigma(k) has the same powerful part as k has, where sigma is the sum of divisors function.
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here (pp = powerful part):
-- * Key lemma: for a prime p and n ≠ 0, p divides pp(n) exactly when p^2 divides n.
-- * sigma(n) is odd whenever every odd prime occurs in n to an even power (so for every square and
--   every twice a square), by multiplicativity of sigma.
-- * Even squares k = j^2 (j even) and twice even squares k = 2m^2 (m even): 4 divides k, so pp(k)
--   is even, while sigma(k) is odd, so pp(sigma(k)) is odd. No such k is a term.
-- * Squares of odd prime powers k = p^(2e): p divides pp(k) but sigma(k) is 1 mod p.
-- * Twice squares of odd prime powers k = 2p^(2e): sigma(k) = 3 * sigma(p^(2e)) = 3 * (1 mod p),
--   so p^2 does not divide sigma(k) (for p = 3 the factor 3 appears only once), but p^2 divides k.
-- Left open: k = w^2 and k = 2w^2 with w odd and having at least two distinct prime factors.

namespace OMA.R_oeis_a386424_R1

/-- No odd square w^2, with w > 1 odd and not a prime power, has pp(sigma(w^2)) = pp(w^2). -/
def H1 : Prop :=
  ∀ w : ℕ, Odd w → 1 < w → ¬ IsPrimePow w →
    OMA.S_oeis_a386424.pp (∑ d ∈ (w ^ 2).divisors, d) ≠ OMA.S_oeis_a386424.pp (w ^ 2)

/-- No 2w^2, with w > 1 odd and not a prime power, has pp(sigma(2w^2)) = pp(2w^2). -/
def H2 : Prop :=
  ∀ w : ℕ, Odd w → 1 < w → ¬ IsPrimePow w →
    OMA.S_oeis_a386424.pp (∑ d ∈ (2 * w ^ 2).divisors, d) ≠ OMA.S_oeis_a386424.pp (2 * w ^ 2)

lemma dvd_pp_iff {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    p ∣ OMA.S_oeis_a386424.pp n ↔ p ^ 2 ∣ n := by
  unfold OMA.S_oeis_a386424.pp
  rw [hp.pow_dvd_iff_le_factorization hn]
  constructor
  · intro h
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h
    rw [Finset.mem_filter] at hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq.1
    have hpq' := (Nat.prime_dvd_prime_iff_eq hp hqp).1 (hp.dvd_of_dvd_pow hpq)
    subst hpq'
    exact hq.2
  · intro h
    have hpn : p ∣ n :=
      (dvd_pow_self p two_ne_zero).trans ((hp.pow_dvd_iff_le_factorization hn).2 h)
    have hmem : p ∈ n.primeFactors.filter (fun q => 2 ≤ n.factorization q) := by
      rw [Finset.mem_filter, Nat.mem_primeFactors]
      exact ⟨⟨hp, hpn, hn⟩, h⟩
    exact (dvd_pow_self p (by omega)).trans
      (Finset.dvd_prod_of_mem (fun q => q ^ n.factorization q) hmem)

lemma pp_ne_of {n m p : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) (hp : p.Prime) (h1 : p ^ 2 ∣ n)
    (h2 : ¬ p ^ 2 ∣ m) : OMA.S_oeis_a386424.pp m ≠ OMA.S_oeis_a386424.pp n := by
  intro h
  exact h2 ((dvd_pp_iff hm hp).1 (h ▸ (dvd_pp_iff hn hp).2 h1))

lemma sigma_pp_pow (p e : ℕ) (hp : p.Prime) :
    ∃ X, ArithmeticFunction.sigma 1 (p ^ e) = p * X + 1 := by
  refine ⟨∑ i ∈ Finset.range e, p ^ i, ?_⟩
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, Finset.sum_range_succ', Finset.mul_sum,
    pow_zero]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma sigma_pow_odd (p e : ℕ) (hp : p.Prime) (h : p = 2 ∨ Even e) :
    Odd (ArithmeticFunction.sigma 1 (p ^ e)) := by
  rcases hp.eq_two_or_odd' with rfl | hpo
  · obtain ⟨X, hX⟩ := sigma_pp_pow 2 e Nat.prime_two
    rw [hX]
    exact ⟨X, by ring⟩
  · have he : Even e := by
      rcases h with h | h
      · subst h; exact absurd hpo (by decide)
      · exact h
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, Nat.odd_iff, Finset.sum_nat_mod]
    have hone : ∀ i ∈ Finset.range (e + 1), p ^ i % 2 = 1 := fun i _ => by
      rw [Nat.pow_mod, Nat.odd_iff.1 hpo, one_pow]; norm_num
    rw [Finset.sum_congr rfl hone, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    obtain ⟨r, hr⟩ := he
    omega

lemma sigma_odd (n : ℕ) (hn : n ≠ 0) (h : ∀ p, p.Prime → p ≠ 2 → Even (n.factorization p)) :
    Odd (ArithmeticFunction.sigma 1 n) := by
  rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization (ArithmeticFunction.sigma 1)
    ArithmeticFunction.isMultiplicative_sigma hn, Nat.odd_iff, Finsupp.prod, Finset.prod_nat_mod]
  have hone : ∀ p ∈ n.factorization.support,
      ArithmeticFunction.sigma 1 (p ^ n.factorization p) % 2 = 1 := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (by rwa [Nat.support_factorization] at hp)
    apply Nat.odd_iff.1
    apply sigma_pow_odd p _ hpp
    by_cases h2 : p = 2
    · exact Or.inl h2
    · exact Or.inr (h p hpp h2)
  rw [Finset.prod_congr rfl hone, Finset.prod_const_one]; norm_num

lemma not_four_dvd {x : ℕ} (hx : Odd x) : ¬ 2 ^ 2 ∣ x := by
  rintro ⟨u, hu⟩
  obtain ⟨t, ht⟩ := hx
  rw [show (2 : ℕ) ^ 2 = 4 by norm_num] at hu
  omega

lemma not_p_dvd_one {p X : ℕ} (hp : p.Prime) (h : p ∣ p * X + 1) : False := by
  have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_right p X)).1 h
  exact hp.one_lt.ne' (Nat.dvd_one.1 h1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a386424.main := by
  intro h1 h2 k hk hpp
  rw [← ArithmeticFunction.sigma_one_apply] at hpp
  constructor
  · rintro ⟨j, rfl⟩
    have hj0 : j ≠ 0 := by rintro rfl; simp at hk
    rcases Nat.even_or_odd j with hje | hjo
    · exfalso
      have hodd : Odd (ArithmeticFunction.sigma 1 (j * j)) := by
        apply sigma_odd _ (by positivity)
        intro p _ _
        rw [Nat.factorization_mul hj0 hj0, Finsupp.add_apply]
        exact ⟨_, rfl⟩
      obtain ⟨r, rfl⟩ := hje
      refine pp_ne_of (by positivity) (by obtain ⟨t, ht⟩ := hodd; omega) Nat.prime_two
        ⟨r * r, by ring⟩ (not_four_dvd hodd) hpp
    · by_cases hj1 : j = 1
      · subst hj1; rfl
      by_cases hpw : IsPrimePow j
      · exfalso
        obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff _).1 hpw
        rw [← pow_add] at hpp
        obtain ⟨X, hX⟩ := sigma_pp_pow p (e + e) hp
        rw [hX] at hpp
        refine pp_ne_of (pow_ne_zero _ hp.ne_zero) (by omega) hp
          (pow_dvd_pow p (by omega)) ?_ hpp
        intro hd
        exact not_p_dvd_one hp ((dvd_pow_self p two_ne_zero).trans hd)
      · exfalso
        apply h1 j hjo (by omega) hpw
        rw [← ArithmeticFunction.sigma_one_apply, sq]
        exact hpp
  · intro m hm
    subst hm
    have hm0 : m ≠ 0 := by rintro rfl; simp at hk
    rcases Nat.even_or_odd m with hme | hmo
    · exfalso
      have hodd : Odd (ArithmeticFunction.sigma 1 (2 * m ^ 2)) := by
        apply sigma_odd _ (by positivity)
        intro p _ hp2
        rw [Nat.factorization_mul (by norm_num) (by positivity), Nat.factorization_pow,
          Nat.prime_two.factorization]
        simp [Ne.symm hp2]
      obtain ⟨r, rfl⟩ := hme
      refine pp_ne_of (by positivity) (by obtain ⟨t, ht⟩ := hodd; omega) Nat.prime_two
        ⟨2 * r ^ 2, by ring⟩ (not_four_dvd hodd) hpp
    · by_cases hm1 : m = 1
      · subst hm1; norm_num
      by_cases hpw : IsPrimePow m
      · exfalso
        obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff _).1 hpw
        have hp2 : p ≠ 2 := by
          rintro rfl
          rw [Nat.odd_iff, Nat.pow_mod] at hmo
          obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
          simp at hmo
        rw [← pow_mul] at hpp
        have hcop : Nat.Coprime 2 (p ^ (e * 2)) :=
          Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2))
        have hs2 : ArithmeticFunction.sigma 1 2 = 3 := by
          rw [ArithmeticFunction.sigma_one_apply]
          decide
        obtain ⟨X, hX⟩ := sigma_pp_pow p (e * 2) hp
        rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, hs2, hX] at hpp
        refine pp_ne_of (by have := hp.pos; positivity) (by omega) hp
          (Dvd.dvd.mul_left (pow_dvd_pow p (by omega)) 2) ?_ hpp
        intro hd
        by_cases hp3 : p = 3
        · subst hp3
          obtain ⟨u, hu⟩ := hd
          rw [show (3 : ℕ) ^ 2 = 9 by norm_num] at hu
          omega
        · have hd1 : p ∣ 3 * (p * X + 1) := (dvd_pow_self p two_ne_zero).trans hd
          rcases (Nat.Prime.dvd_mul hp).1 hd1 with h3 | h3
          · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h3)
          · exact not_p_dvd_one hp h3
      · exfalso
        apply h2 m hmo (by omega) hpw
        rw [← ArithmeticFunction.sigma_one_apply]
        exact hpp

end OMA.R_oeis_a386424_R1
