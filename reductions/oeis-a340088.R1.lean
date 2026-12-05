import OMAStatements.S_oeis_a340088

-- Reduction oeis-a340088.R1 of A340088: the infinitary analog of Lehmer's totient problem.
-- Credit: @bepolabs
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- main proves: a(1) = 1; a(p^(2^k)) = 1 (then iphi = n - 1); and no even n with an odd prime
-- factor has a(n) = 1 (iphi(n) is then even while n - 1 is odd).
-- H1: prime powers n = p^e with a(n) = 1 are Fermi-Dirac primes (expected to follow from
-- p^a - 1 | p^b - 1 <-> a | b applied to the set bits of e).
-- H2: no odd n with at least two distinct prime factors has a(n) = 1 (the genuine Lehmer-type core).

namespace OMA.R_oeis_a340088_R1

open OMA.S_oeis_a340088

def H1 : Prop := ∀ n : ℕ, n.primeFactors.card = 1 → a n = 1 → IsFermiDiracPrime n

def H2 : Prop := ∀ n : ℕ, Odd n → 2 ≤ n.primeFactors.card → a n ≠ 1

lemma iphi_pos (n : ℕ) : 0 < iphi n := by
  unfold iphi
  apply Finset.prod_pos
  intro p hp
  have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
  apply Finset.prod_pos
  intro i _
  split_ifs
  · have : 1 < p ^ (2 ^ i) := Nat.one_lt_pow (by positivity) (by omega)
    omega
  · norm_num

lemma iphi_dvd_of_a (n : ℕ) (h : a n = 1) : iphi n ∣ n - 1 := by
  unfold a at h
  have hpos := iphi_pos n
  have hg : 0 < Nat.gcd (n - 1) (iphi n) := Nat.gcd_pos_of_pos_right _ hpos
  have hdvd : Nat.gcd (n - 1) (iphi n) ∣ iphi n := Nat.gcd_dvd_right _ _
  have heq : iphi n = Nat.gcd (n - 1) (iphi n) := by
    rw [Nat.div_eq_iff_eq_mul_left hg hdvd] at h
    omega
  rw [heq]
  exact Nat.gcd_dvd_left _ _

lemma two_dvd_iphi (n p : ℕ) (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) (hodd : p ≠ 2) :
    2 ∣ iphi n := by
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpn, hn⟩
  have he : n.factorization p ≠ 0 := by
    have := (Nat.Prime.dvd_iff_one_le_factorization hp hn).1 hpn
    omega
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero he
  have hile : 2 ^ i ≤ n.factorization p := Nat.ge_two_pow_of_testBit hi
  have hilt : i < n.factorization p + 1 := by
    have := Nat.lt_two_pow_self (n := i)
    omega
  unfold iphi
  apply dvd_trans _ (Finset.dvd_prod_of_mem _ hmem)
  apply dvd_trans _ (Finset.dvd_prod_of_mem _ (Finset.mem_range.2 hilt))
  rw [if_pos hi]
  have hpo : Odd p := hp.odd_of_ne_two hodd
  have hpow : Odd (p ^ (2 ^ i)) := hpo.pow
  have h1 : 1 ≤ p ^ (2 ^ i) := Nat.one_le_pow _ _ hp.pos
  rcases hpow with ⟨t, ht⟩
  exact ⟨t, by omega⟩

lemma even_case (n : ℕ) (hn : 1 ≤ n) (he : Even n) (p : ℕ) (hp : p.Prime) (hpn : p ∣ n)
    (hp2 : p ≠ 2) (ha : a n = 1) : False := by
  have h2 := two_dvd_iphi n p (by omega) hp hpn hp2
  have h3 := dvd_trans h2 (iphi_dvd_of_a n ha)
  rcases he with ⟨t, ht⟩
  omega

lemma a_one : a 1 = 1 := by
  simp [a, iphi]

lemma a_fd (p k : ℕ) (hp : p.Prime) : a (p ^ (2 ^ k)) = 1 := by
  have hpos : 0 < 2 ^ k := by positivity
  have hiphi : iphi (p ^ (2 ^ k)) = p ^ (2 ^ k) - 1 := by
    unfold iphi
    rw [Nat.primeFactors_prime_pow (by omega) hp, Finset.prod_singleton]
    have hfe : (p ^ (2 ^ k)).factorization p = 2 ^ k := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, hp.factorization_self, smul_eq_mul, mul_one]
    rw [hfe]
    rw [Finset.prod_eq_single k]
    · rw [if_pos (by simp [Nat.testBit_two_pow])]
    · intro i _ hik
      rw [if_neg (by simp [Nat.testBit_two_pow]; omega)]
    · intro hk
      exfalso
      apply hk
      have := Nat.lt_two_pow_self (n := k)
      exact Finset.mem_range.2 (by omega)
  have hbig : 1 < p ^ (2 ^ k) := Nat.one_lt_pow (by omega) hp.one_lt
  unfold a
  rw [hiphi, Nat.gcd_self, Nat.div_self (by omega)]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a340088.main := by
  intro h1 h2 n hn
  constructor
  · intro ha
    by_cases hn1 : n = 1
    · exact Or.inl hn1
    right
    have hcard : n.primeFactors.card ≠ 0 := by
      intro h0
      rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty] at h0
      omega
    rcases (show n.primeFactors.card = 1 ∨ 2 ≤ n.primeFactors.card by omega) with hc | hc
    · exact h1 n hc ha
    · rcases Nat.even_or_odd n with he | ho
      · exfalso
        obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (show 1 < n.primeFactors.card by omega)
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hqq := Nat.prime_of_mem_primeFactors hq
        by_cases hp2 : p = 2
        · have hq2 : q ≠ 2 := by omega
          exact even_case n hn he q hqq (Nat.dvd_of_mem_primeFactors hq) hq2 ha
        · exact even_case n hn he p hpp (Nat.dvd_of_mem_primeFactors hp) hp2 ha
      · exact absurd ha (h2 n ho hc)
  · rintro (rfl | ⟨p, k, hp, rfl⟩)
    · exact a_one
    · exact a_fd p k hp

end OMA.R_oeis_a340088_R1
