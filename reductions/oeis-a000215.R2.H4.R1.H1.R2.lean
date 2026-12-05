import OMAReductions.R_oeis_a000215_R2_H4_R1

-- Reduction oeis-a000215.R2.H4.R1.H1.R2 of step oeis-a000215.R2.H4.R1.H1
-- Credit: @joe-salamy
-- Step H1 is the case x = 4 mod 8 of Hasler's converse; write x = 4t with t odd. Its hypotheses
-- already exclude t = p^k and t = 3p^k, force every decomposition t = p^a * r (p^a < r, r prime)
-- to have p = 3 and 1 < a, and exclude t = 36 * 11^k and 36 * 71^k. This reduction splits by the
-- shape of the odd part t: two distinct primes with the smaller prime power beating the larger
-- prime, two distinct primes the other way round (the rule above then rewrites t as 3^a q^b), and
-- three or more distinct primes.

namespace OMA.R_oeis_a000215_R2_H4_R1_H1_R2

/-- Two primes p < q, the smaller one raised to a power that beats the larger prime. -/
def H1 : Prop := ∀ x : ℕ, 4 < x → x % 8 = 4 → ¬ (x - 1).Prime →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → k ≠ 0 → x ≠ 4 * p ^ k ∧ x ≠ 12 * p ^ k) →
    (∀ p r a : ℕ, p.Prime → r.Prime → p ≠ 2 → r ≠ 2 → a ≠ 0 →
      p ^ a < r → x = 4 * p ^ a * r → p = 3 ∧ 1 < a ∧ 5 ∣ x - 1) →
    (∀ k : ℕ, k ≠ 0 → x ≠ 36 * 11 ^ k ∧ x ≠ 36 * 71 ^ k) →
    (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q ∣ x ^ 2 + 1 ∧
      r ∣ x ^ 2 + 1 ∧ q % 16 ≠ 1 ∧ r % 16 ≠ 1 ∧ jacobiSym (x + 1 : ℕ) q = -1) →
    (∀ m : ℕ, m ∣ x ^ 2 + 1 → m < 2 ^ (m.primeFactors.lcm fun q => x.gcd (q - 1))) →
    (∀ q e h : ℕ, q.Prime → 0 < e → q ^ e * (2 ^ h + 1) ≠ x ^ 2 + 1) →
    (∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p < q ∧ 2 ≤ a ∧ 1 ≤ b ∧
      q < p ^ a ∧ x = 4 * (p ^ a * q ^ b)) →
    ¬ (x ^ 4 - 1 ∣ 2 ^ x - 1)

/-- Three distinct odd primes. -/
def H2 : Prop := ∀ x : ℕ, 4 < x → x % 8 = 4 → ¬ (x - 1).Prime →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → k ≠ 0 → x ≠ 4 * p ^ k ∧ x ≠ 12 * p ^ k) →
    (∀ p r a : ℕ, p.Prime → r.Prime → p ≠ 2 → r ≠ 2 → a ≠ 0 →
      p ^ a < r → x = 4 * p ^ a * r → p = 3 ∧ 1 < a ∧ 5 ∣ x - 1) →
    (∀ k : ℕ, k ≠ 0 → x ≠ 36 * 11 ^ k ∧ x ≠ 36 * 71 ^ k) →
    (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q ∣ x ^ 2 + 1 ∧
      r ∣ x ^ 2 + 1 ∧ q % 16 ≠ 1 ∧ r % 16 ≠ 1 ∧ jacobiSym (x + 1 : ℕ) q = -1) →
    (∀ m : ℕ, m ∣ x ^ 2 + 1 → m < 2 ^ (m.primeFactors.lcm fun q => x.gcd (q - 1))) →
    (∀ q e h : ℕ, q.Prime → 0 < e → q ^ e * (2 ^ h + 1) ≠ x ^ 2 + 1) →
    (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p * q * r ∣ x) →
    ¬ (x ^ 4 - 1 ∣ 2 ^ x - 1)

/-- The pinned two-prime family t = 3^a q^b with a > 1 and 3^a < q. -/
def H3 : Prop := ∀ x : ℕ, 4 < x → x % 8 = 4 → ¬ (x - 1).Prime →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → k ≠ 0 → x ≠ 4 * p ^ k ∧ x ≠ 12 * p ^ k) →
    (∀ p r a : ℕ, p.Prime → r.Prime → p ≠ 2 → r ≠ 2 → a ≠ 0 →
      p ^ a < r → x = 4 * p ^ a * r → p = 3 ∧ 1 < a ∧ 5 ∣ x - 1) →
    (∀ k : ℕ, k ≠ 0 → x ≠ 36 * 11 ^ k ∧ x ≠ 36 * 71 ^ k) →
    (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q ∣ x ^ 2 + 1 ∧
      r ∣ x ^ 2 + 1 ∧ q % 16 ≠ 1 ∧ r % 16 ≠ 1 ∧ jacobiSym (x + 1 : ℕ) q = -1) →
    (∀ m : ℕ, m ∣ x ^ 2 + 1 → m < 2 ^ (m.primeFactors.lcm fun q => x.gcd (q - 1))) →
    (∀ q e h : ℕ, q.Prime → 0 < e → q ^ e * (2 ^ h + 1) ≠ x ^ 2 + 1) →
    (∃ a q b : ℕ, 2 ≤ a ∧ q.Prime ∧ q ≠ 2 ∧ 3 ^ a < q ∧ 1 ≤ b ∧
      x = 4 * (3 ^ a * q ^ b)) →
    ¬ (x ^ 4 - 1 ∣ 2 ^ x - 1)

/-- Two primes p < q with p^a < q and b >= 2, the case where the rule above sees no prime. -/
def H4 : Prop := ∀ x : ℕ, 4 < x → x % 8 = 4 → ¬ (x - 1).Prime →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → k ≠ 0 → x ≠ 4 * p ^ k ∧ x ≠ 12 * p ^ k) →
    (∀ p r a : ℕ, p.Prime → r.Prime → p ≠ 2 → r ≠ 2 → a ≠ 0 →
      p ^ a < r → x = 4 * p ^ a * r → p = 3 ∧ 1 < a ∧ 5 ∣ x - 1) →
    (∀ k : ℕ, k ≠ 0 → x ≠ 36 * 11 ^ k ∧ x ≠ 36 * 71 ^ k) →
    (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q ∣ x ^ 2 + 1 ∧
      r ∣ x ^ 2 + 1 ∧ q % 16 ≠ 1 ∧ r % 16 ≠ 1 ∧ jacobiSym (x + 1 : ℕ) q = -1) →
    (∀ m : ℕ, m ∣ x ^ 2 + 1 → m < 2 ^ (m.primeFactors.lcm fun q => x.gcd (q - 1))) →
    (∀ q e h : ℕ, q.Prime → 0 < e → q ^ e * (2 ^ h + 1) ≠ x ^ 2 + 1) →
    (∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p < q ∧ 1 ≤ a ∧ 2 ≤ b ∧
      p ^ a < q ∧ x = 4 * (p ^ a * q ^ b)) →
    ¬ (x ^ 4 - 1 ∣ 2 ^ x - 1)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a000215_R2_H4_R1.H1 := by
  intro u1 u2 u3 u4 x big h8 np ne4 rule ne36 sym mb cof test
  obtain ⟨t, rfl, htodd⟩ : ∃ t : ℕ, x = 4 * t ∧ Odd t := by
    refine ⟨x / 4, by omega, ?_⟩
    obtain ⟨j, hj⟩ : ∃ j, x = 8 * j + 4 := ⟨x / 8, by omega⟩
    rw [hj]
    exact ⟨j, by omega⟩
  have h2t : ¬ 2 ∣ t := by
    obtain ⟨c, hc⟩ := htodd
    intro h
    omega
  have ht3 : 3 ≤ t := by omega
  have ht1 : t ≠ 1 := by omega
  have ht0 : t ≠ 0 := by omega
  have ntpow : ∀ p k : ℕ, p.Prime → p ≠ 2 → k ≠ 0 → t ≠ p ^ k := by
    intro p k hp' hp2' hk h
    exact (ne4 p k hp' hp2' hk).1 (by rw [h])
  set p := t.minFac with hpdef
  have hp : p.Prime := by rw [hpdef]; exact Nat.minFac_prime ht1
  have hpdvd : p ∣ t := by rw [hpdef]; exact Nat.minFac_dvd t
  have hp2 : p ≠ 2 := fun h => h2t (h ▸ hpdvd)
  obtain ⟨a, s, hps, hte⟩ := Nat.exists_eq_pow_mul_and_not_dvd ht0 p hp.ne_one
  have hte' : t = p ^ a * s := hte
  have ha1 : a ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hte'
    exact hps (hte' ▸ hpdvd)
  have ht2p : 2 ≤ p := hp.two_le
  by_cases hs1 : s = 1
  · exact ntpow p a hp hp2 ha1 (by rw [hs1, mul_one] at hte'; exact hte')
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hte'
    omega
  have hs2 : 1 < s := by omega
  set q := s.minFac with hqdef
  have hq : q.Prime := by rw [hqdef]; exact Nat.minFac_prime hs1
  have hqdvd : q ∣ s := by rw [hqdef]; exact Nat.minFac_dvd s
  obtain ⟨b, r, hqr, hse⟩ := Nat.exists_eq_pow_mul_and_not_dvd hs0 q hq.ne_one
  have hse' : s = q ^ b * r := hse
  have hq2 : q ≠ 2 := by
    intro h
    have h2s : 2 ∣ s := h ▸ hqdvd
    have h2s' : 2 ∣ q ^ b * r := by rw [← hse']; exact h2s
    exact h2t (by rw [hte', hse']; exact dvd_mul_of_dvd_right h2s' (p ^ a))
  have hst : s ∣ t := ⟨p ^ a, by rw [hte']; exact mul_comm _ _⟩
  have hpq_ne : p ≠ q := by
    intro h
    have hps2 : p ∣ s := by rw [h]; exact hqdvd
    exact hps hps2
  have hpq_lt : p < q :=
    lt_of_le_of_ne (Nat.minFac_le_of_dvd hq.two_le (hqdvd.trans hst)) hpq_ne
  have hb1 : b ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hse'
    exact hqr (hse' ▸ hqdvd)
  by_cases hr1 : r = 1
  · have ht2 : t = p ^ a * q ^ b := by rw [hte', hse', hr1, mul_one]
    have hbpos : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb1
    rcases lt_trichotomy (p ^ a) q with hlt | heqp | hgt
    · rcases eq_or_lt_of_le hbpos with hb1' | hb2
      · obtain ⟨hp3, ha3, _⟩ :=
          rule p q a hp hq hp2 hq2 ha1 hlt (by subst hb1'; rw [ht2, pow_one]; ring)
        exact u3 (4 * t) big h8 np ne4 rule ne36 sym mb cof
          ⟨a, q, b, by omega, hq, hq2, by rw [hp3] at hlt; exact hlt, hbpos,
            by rw [ht2, hp3]⟩ test
      · exact u4 (4 * t) big h8 np ne4 rule ne36 sym mb cof
          ⟨p, q, a, b, hp, hq, hp2, hq2, hpq_lt, by omega, by omega, hlt,
            by rw [ht2]⟩ test
    · have hqpa : q ∣ p ^ a := by rw [← heqp]
      have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqpa)
      exact hpq_ne hqp.symm
    · have ha2' : 2 ≤ a := by
        by_contra h
        have hle : a ≤ 1 := by omega
        have hp1 : 1 ≤ p := by omega
        have hb := Nat.pow_le_pow_right hp1 hle
        rw [pow_one] at hb
        omega
      exact u1 (4 * t) big h8 np ne4 rule ne36 sym mb cof
        ⟨p, q, a, b, hp, hq, hp2, hq2, hpq_lt, ha2', hbpos, hgt,
          by rw [ht2]⟩ test
  · have hr0 : r ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hse'
      omega
    obtain ⟨rr, hrr, hrdvd⟩ := Nat.exists_prime_and_dvd hr1
    have hrs : rr ∣ s := hrdvd.trans ⟨q ^ b, by rw [hse', mul_comm]⟩
    have hstep : p * q * rr ∣ p ^ a * q ^ b * r :=
      mul_dvd_mul
        (mul_dvd_mul (dvd_pow_self p ha1) (dvd_pow_self q hb1))
        hrdvd
    have hprod : p ^ a * q ^ b * r = t := by rw [mul_assoc, ← hse', ← hte']
    exact u2 (4 * t) big h8 np ne4 rule ne36 sym mb cof
      ⟨p, q, rr, hp, hq, hrr, by rw [← hprod]; exact dvd_mul_of_dvd_right hstep 4⟩ test

end OMA.R_oeis_a000215_R2_H4_R1_H1_R2
