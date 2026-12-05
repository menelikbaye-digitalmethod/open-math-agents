import OMAReductions.R_oeis_a105402_R1

-- Reduction oeis-a105402.R1.H2.R1 of step oeis-a105402.R1.H2
-- Credit: @journeyseeker29-dotcom
--
-- Step H2: no odd square k > 1 that is not a prime power is a term (every prime factor of sigma(k)
-- divides k). Split by the number of distinct prime factors (at least 2, since k is not a prime power):
-- * two primes, k = p^(2a) q^(2b): sigma(k) = sigma(p^(2a)) sigma(q^(2b)), and sigma(p^e) = 1 + p + ... + p^e
--   is prime to p, so the term condition forces sigma(p^(2a)) to be a power of q and sigma(q^(2b)) a power
--   of p. H1 says these two exponential equations never hold at once (no solution found for odd primes
--   p < 20000, a <= 5, b <= 7);
-- * three or more primes: H2.

namespace OMA.R_oeis_a105402_R1_H2_R1

open OMA.S_oeis_a105402 ArithmeticFunction

/-- For distinct odd primes p, q, sigma(p^(2a)) a power of q and sigma(q^(2b)) a power of p never hold
together. -/
def H1 : Prop := ∀ p q a b i j : ℕ, p.Prime → q.Prime → p ≠ q → Odd p → Odd q → 0 < a → 0 < b →
    sigma 1 (p ^ (2 * a)) = q ^ i → sigma 1 (q ^ (2 * b)) = p ^ j → False

/-- No odd square term has three or more distinct prime factors. -/
def H2 : Prop := ∀ k : ℕ, IsTerm k → Odd k → (∀ p, Even (k.factorization p)) →
    3 ≤ k.primeFactors.card → False

lemma not_dvd_sigma_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) : ¬ p ∣ sigma 1 (p ^ e) := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ']
  intro h
  have h2 : p ∣ ∑ i ∈ Finset.range e, p ^ (i + 1) :=
    Finset.dvd_sum fun i _ => dvd_pow_self p (Nat.succ_ne_zero i)
  have h3 : p ∣ p ^ 0 := (Nat.dvd_add_right h2).mp h
  rw [pow_zero, Nat.dvd_one] at h3
  exact hp.ne_one h3

lemma eq_pow_of_dvd {p q n m : ℕ} (hn0 : n ≠ 0) (hnm : n ∣ m) (hm0 : m ≠ 0)
    (hpf : m.primeFactors ⊆ {p, q}) (hpn : ¬ p ∣ n) : ∃ i, n = q ^ i := by
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn0 ?_⟩
  intro d hd hdn
  have hdm : d ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hd, hdn.trans hnm, hm0⟩
  rcases Finset.mem_insert.mp (hpf hdm) with h | h
  · subst h
    exact absurd hdn hpn
  · exact Finset.mem_singleton.mp h

theorem main : H1 → H2 → OMA.R_oeis_a105402_R1.H2 := by
  intro h1 h2 k hk hodd hk1 hev hnpp
  have hk0 : k ≠ 0 := by omega
  have hcard1 : k.primeFactors.card ≠ 1 := fun h =>
    hnpp (isPrimePow_iff_card_primeFactors_eq_one.mpr h)
  have hcard0 : k.primeFactors.card ≠ 0 := by
    intro h
    rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty] at h
    omega
  by_cases h3 : 3 ≤ k.primeFactors.card
  · exact h2 k hk hodd hev h3
  have hc2 : k.primeFactors.card = 2 := by omega
  obtain ⟨p, q, hpq, hS⟩ := Finset.card_eq_two.mp hc2
  have hpS : p ∈ k.primeFactors := by rw [hS]; simp
  have hqS : q ∈ k.primeFactors := by rw [hS]; simp
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpS
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hqS
  have hpodd : Odd p := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hpS)
  have hqodd : Odd q := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hqS)
  have hkpq : k = p ^ k.factorization p * q ^ k.factorization q := by
    conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hk0]
    rw [Finsupp.prod, Nat.support_factorization, hS, Finset.prod_pair hpq]
  have hcop : Nat.Coprime (p ^ k.factorization p) (q ^ k.factorization q) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hq).mpr hpq)
  have hsig : sigma 1 k = sigma 1 (p ^ k.factorization p) * sigma 1 (q ^ k.factorization q) := by
    conv_lhs => rw [hkpq]
    exact isMultiplicative_sigma.map_mul_of_coprime hcop
  have hs0 : sigma 1 k ≠ 0 := (sigma_pos 1 k hk0).ne'
  have hsp0 : sigma 1 (p ^ k.factorization p) ≠ 0 :=
    (sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero)).ne'
  have hsq0 : sigma 1 (q ^ k.factorization q) ≠ 0 :=
    (sigma_pos 1 _ (pow_ne_zero _ hq.ne_zero)).ne'
  have hpf : (sigma 1 k).primeFactors ⊆ {p, q} := hS ▸ hk.2
  have hpf' : (sigma 1 k).primeFactors ⊆ {q, p} := by
    rw [Finset.pair_comm]
    exact hpf
  obtain ⟨i, hi⟩ := eq_pow_of_dvd hsp0 (by rw [hsig]; exact dvd_mul_right _ _) hs0 hpf
    (not_dvd_sigma_prime_pow hp _)
  obtain ⟨j, hj⟩ := eq_pow_of_dvd hsq0 (by rw [hsig]; exact dvd_mul_left _ _) hs0 hpf'
    (not_dvd_sigma_prime_pow hq _)
  have hep : 0 < k.factorization p :=
    hp.factorization_pos_of_dvd hk0 (Nat.dvd_of_mem_primeFactors hpS)
  have heq : 0 < k.factorization q :=
    hq.factorization_pos_of_dvd hk0 (Nat.dvd_of_mem_primeFactors hqS)
  obtain ⟨a, ha⟩ := hev p
  obtain ⟨b, hb⟩ := hev q
  apply h1 p q a b i j hp hq hpq hpodd hqodd (by omega) (by omega)
  · rw [show 2 * a = k.factorization p by omega]
    exact hi
  · rw [show 2 * b = k.factorization q by omega]
    exact hj

end OMA.R_oeis_a105402_R1_H2_R1
