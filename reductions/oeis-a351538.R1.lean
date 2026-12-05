import OMAStatements.S_oeis_a351538

-- Reduction oeis-a351538.R1 of A351538: Numbers k such that both k and sigma(k) are congruent to 2 modulo 4 and the 3-adic valuation of sigma(k) is exactly 1.
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Write a term as k = 2 * m with m odd, so sigma(k) = 3 * sigma(m). Proved here:
-- * m = 1 is not a term (sigma(2) = 3 is not 2 mod 4).
-- * every m = p^j (p an odd prime) gives A351555(k) > 0. Since sigma(p^j) is 2 mod 4, j is odd,
--   so p + 1 = 2u divides sigma(p^j); u is odd (else 4 divides sigma(p^j)), u > 1, and 3 does not
--   divide u (else 9 divides sigma(k)). Any prime factor r of u is odd, not 3, below p, so r does
--   not divide k, and r is neither 3 = nextprime(2) nor nextprime(p) > p, so r does not divide
--   A003961(k). It divides sigma(k), so r is counted by A351555(k).
-- * m is not a square: an odd square has odd sigma, but sigma(m) is 2 mod 4.
-- * m is not squarefree with two or more prime factors: then sigma(m) is a product of at least two
--   even numbers q + 1, so 4 divides sigma(m).
-- This covers 26, 74, 122, 146, ... (all k = 2p^j). Left open: m with at least two distinct prime
-- factors that is neither a square nor squarefree, split by whether m has exactly two or at least
-- three. (If an odd perfect number m with 3 not dividing m existed, k = 2m would be a term with
-- A351555(k) = 0.)

namespace OMA.R_oeis_a351538_R1

open ArithmeticFunction Finset

open scoped sigma

/-- Terms `k` for which `k / 2` has exactly two distinct prime factors and is neither a square
nor squarefree. -/
def H1 : Prop :=
  ∀ k : ℕ, OMA.S_oeis_a351538.InSeq k → (k / 2).primeFactors.card = 2 →
    ¬ IsSquare (k / 2) → ¬ Squarefree (k / 2) → OMA.S_oeis_a351538.A351555 k ≠ 0

/-- Terms `k` for which `k / 2` has at least three distinct prime factors and is neither a square
nor squarefree. -/
def H2 : Prop :=
  ∀ k : ℕ, OMA.S_oeis_a351538.InSeq k → 3 ≤ (k / 2).primeFactors.card →
    ¬ IsSquare (k / 2) → ¬ Squarefree (k / 2) → OMA.S_oeis_a351538.A351555 k ≠ 0

lemma sig_eq (n : ℕ) : OMA.S_oeis_a351538.sigma n = σ 1 n := rfl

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

/-- `p + 1` divides a geometric sum with an even number of terms. -/
lemma succ_dvd_geom (p j : ℕ) : p + 1 ∣ ∑ i ∈ Finset.range (2 * j), p ^ i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      add_assoc]
    exact dvd_add ih ⟨p ^ (2 * j), by ring⟩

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

/-- For odd squarefree `n` with at least two prime factors, `4` divides `sigma(n)`. -/
lemma four_dvd_sigma_sqfree (n : ℕ) (hn : Squarefree n) (ho : Odd n)
    (hc : 2 ≤ n.primeFactors.card) : 4 ∣ σ 1 n := by
  have hn0 : n ≠ 0 := hn.ne_zero
  rw [IsMultiplicative.multiplicative_factorization (σ 1) isMultiplicative_sigma hn0,
    Finsupp.prod, Nat.support_factorization]
  have h2 : ∏ _p ∈ n.primeFactors, 2 ∣ ∏ p ∈ n.primeFactors, σ 1 (p ^ n.factorization p) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpo : p % 2 = 1 := Nat.odd_iff.mp (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
    have hk1 : n.factorization p ≤ 1 := hn.natFactorization_le_one p
    have hk0 := hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hk : n.factorization p = 1 := by omega
    rw [hk, sigma_one_apply_prime_pow hpp, Finset.sum_range_succ, Finset.sum_range_one, pow_zero,
      pow_one]
    exact Nat.dvd_of_mod_eq_zero (by omega)
  rw [Finset.prod_const] at h2
  have h4 : 4 ∣ 2 ^ n.primeFactors.card := by
    have := pow_dvd_pow 2 hc
    rwa [show (2 : ℕ) ^ 2 = 4 by norm_num] at this
  exact dvd_trans h4 h2

/-- The next prime after a prime `q` is larger than `q`. -/
lemma next_prime_gt (q : ℕ) (hq : q.Prime) :
    q < Nat.nth Nat.Prime (Nat.count Nat.Prime q + 1) := by
  have h := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    (Nat.lt_succ_self (Nat.count Nat.Prime q))
  rwa [Nat.nth_count hq] at h

/-- A prime dividing `A003961 n` is the next prime of some prime factor of `n`. -/
lemma dvd_A003961 {r n : ℕ} (hr : r.Prime) (h : r ∣ OMA.S_oeis_a351538.A003961 n) :
    ∃ q ∈ n.primeFactors, r = Nat.nth Nat.Prime (Nat.count Nat.Prime q + 1) := by
  unfold OMA.S_oeis_a351538.A003961 at h
  rw [Finsupp.prod, Nat.support_factorization] at h
  obtain ⟨q, hq, hd⟩ := hr.prime.exists_mem_finset_dvd h
  exact ⟨q, hq, (Nat.prime_dvd_prime_iff_eq hr (Nat.prime_nth_prime _)).mp (hr.dvd_of_dvd_pow hd)⟩

/-- The prime power case `k = 2 * p ^ j`. -/
lemma prime_pow_case (p j : ℕ) (hp : p.Prime) (hpo : Odd p)
    (hS : σ 1 (2 * p ^ j) = 3 * σ 1 (p ^ j))
    (hs4 : σ 1 (2 * p ^ j) % 4 = 2) (hs3 : (σ 1 (2 * p ^ j)).factorization 3 = 1) :
    OMA.S_oeis_a351538.A351555 (2 * p ^ j) ≠ 0 := by
  rw [sigma_one_apply_prime_pow hp] at hS
  set S := ∑ i ∈ Finset.range (j + 1), p ^ i with hSdef
  have hS4 : S % 4 = 2 := by omega
  have hne : σ 1 (2 * p ^ j) ≠ 0 := by omega
  have h3S : ¬ 3 ∣ S := by
    intro h3
    have h9 : 3 ^ 2 ∣ σ 1 (2 * p ^ j) := by
      rw [hS, pow_two]
      exact Nat.mul_dvd_mul_left 3 h3
    have := (Nat.prime_three.pow_dvd_iff_le_factorization hne).mp h9
    omega
  have hpar := geom_mod_two p hpo (j + 1)
  rw [← hSdef] at hpar
  obtain ⟨t, ht⟩ : ∃ t, j + 1 = 2 * t := ⟨(j + 1) / 2, by omega⟩
  have hdvd : p + 1 ∣ S := by
    rw [hSdef, ht]
    exact succ_dvd_geom p t
  have hp2 := hp.two_le
  have hpodd := Nat.odd_iff.mp hpo
  obtain ⟨u, hu⟩ : ∃ u, p + 1 = 2 * u := ⟨(p + 1) / 2, by omega⟩
  rw [hu] at hdvd
  have huS : u ∣ S := dvd_trans (dvd_mul_left u 2) hdvd
  have hu2 : ¬ 2 ∣ u := by
    intro h2
    obtain ⟨w, hw⟩ := h2
    have h4 : 4 ∣ S := dvd_trans (⟨w, by rw [hw]; ring⟩ : 4 ∣ 2 * u) hdvd
    omega
  have hu3 : ¬ 3 ∣ u := fun h => h3S (dvd_trans h huS)
  have hu1 : u ≠ 1 := by omega
  have hr : u.minFac.Prime := Nat.minFac_prime hu1
  have hru : u.minFac ∣ u := Nat.minFac_dvd u
  have hrle : u.minFac ≤ u := Nat.minFac_le (by omega)
  set r := u.minFac with hrdef
  have hr2 : r ≠ 2 := by
    intro h
    rw [h] at hru
    exact hu2 hru
  have hr3 : r ≠ 3 := by
    intro h
    rw [h] at hru
    exact hu3 hru
  have hrp : r < p := by omega
  have hrS : r ∣ σ 1 (2 * p ^ j) := by
    rw [hS]
    exact dvd_mul_of_dvd_right (dvd_trans hru huS) 3
  have hrk : ¬ r ∣ 2 * p ^ j := by
    intro h
    rcases (Nat.Prime.dvd_mul hr).mp h with h | h
    · exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
    · have := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h)
      omega
  have hnotA : ¬ r ∣ OMA.S_oeis_a351538.A003961 (2 * p ^ j) := by
    intro h
    obtain ⟨q, hq, hqe⟩ := dvd_A003961 hr h
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    rcases (Nat.Prime.dvd_mul hqp).mp (Nat.dvd_of_mem_primeFactors hq) with h | h
    · have hq2 := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp h
      rw [hq2, show Nat.count Nat.Prime 2 = 0 by decide, zero_add,
        Nat.nth_prime_one_eq_three] at hqe
      exact hr3 hqe
    · have hqp' := (Nat.prime_dvd_prime_iff_eq hqp hp).mp (hqp.dvd_of_dvd_pow h)
      have := next_prime_gt q hqp
      rw [← hqe] at this
      omega
  have hfac : (2 * p ^ j).factorization r ≠ (σ 1 (2 * p ^ j)).factorization r := by
    rw [Nat.factorization_eq_zero_of_not_dvd hrk]
    have := hr.factorization_pos_of_dvd hne hrS
    omega
  unfold OMA.S_oeis_a351538.A351555
  apply Finset.card_ne_zero.mpr
  exact ⟨r, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr, hrS, hne⟩, hr2, hnotA, hfac⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351538.main := by
  intro h1 h2 k hk
  have hT := hk
  obtain ⟨hk4, hs4, hs3⟩ := hk
  rw [sig_eq] at hs4 hs3
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
  have hm2 : 2 * m / 2 = m := by omega
  have hmo : m % 2 = 1 := by omega
  have hcop : Nat.Coprime 2 m := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hmo)
  have hσ2 : σ 1 2 = 3 := by
    rw [sigma_one_apply, Nat.Prime.sum_divisors Nat.prime_two]
  have hS : σ 1 (2 * m) = 3 * σ 1 m := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, hσ2]
  rcases Nat.lt_or_ge m.primeFactors.card 2 with hc | hc
  · rcases Nat.lt_or_ge m.primeFactors.card 1 with hc0 | hc1
    · have he : m.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [Nat.primeFactors_eq_empty] at he
      have hm1 : m = 1 := by omega
      subst hm1
      rw [isMultiplicative_sigma.map_one] at hS
      omega
    · have hpp : IsPrimePow m := isPrimePow_iff_card_primeFactors_eq_one.mpr (by omega)
      obtain ⟨p, j, hp, hj, rfl⟩ := (isPrimePow_nat_iff m).1 hpp
      have hpo : Odd p := (Nat.odd_iff.mpr hmo).of_dvd_nat (dvd_pow_self p hj.ne')
      exact prime_pow_case p j hp hpo hS hs4 hs3
  · have hσm : σ 1 m % 4 = 2 := by omega
    have hsq : ¬ IsSquare m := by
      intro h
      have := Nat.odd_iff.mp (sigma_odd_of_square m (Nat.odd_iff.mpr hmo) h)
      omega
    have hsf : ¬ Squarefree m := by
      intro h
      have := four_dvd_sigma_sqfree m h (Nat.odd_iff.mpr hmo) hc
      omega
    rw [← hm2] at hsq hsf
    rcases Nat.lt_or_ge m.primeFactors.card 3 with hc2 | hc3
    · exact h1 (2 * m) hT (by rw [hm2]; omega) hsq hsf
    · exact h2 (2 * m) hT (by rw [hm2]; omega) hsq hsf

end OMA.R_oeis_a351538_R1
