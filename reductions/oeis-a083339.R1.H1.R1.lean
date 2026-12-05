import OMAReductions.R_oeis_a083339_R1

-- Reduction oeis-a083339.R1.H1.R1 of step oeis-a083339.R1.H1
-- Credit: @Alewawa

namespace OMA.R_oeis_a083339_R1_H1_R1

/-- A proper odd prime divisor can be completed to a three-prime sum
when it has the same residue modulo four as the number. -/
def H1 : Prop :=
  ∀ n p : ℕ, p.Prime → Odd p → p ∣ n → p < n → n % 4 = p % 4 →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p + q + r = n

/-- Every power of two from eight onward is a sum of two primes. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 2 ^ k

theorem main : H1 → H2 → OMA.R_oeis_a083339_R1.H1 := by
  intro h1 h2 m hm hm4
  by_cases hodd : ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ m
  · obtain ⟨p, hp, hpodd, hpm⟩ := hodd
    have hpn : p ∣ m + p := dvd_add hpm dvd_rfl
    have hlt : p < m + p := by omega
    have hmod : (m + p) % 4 = p % 4 := by omega
    obtain ⟨q, r, hq, hr, hsum⟩ := h1 (m + p) p hp hpodd hpn hlt hmod
    exact ⟨q, r, hq, hr, by omega⟩
  · have hpow : m = 2 ^ m.primeFactorsList.length :=
      Nat.eq_prime_pow_of_unique_prime_dvd (by omega) fun hp hpm =>
        hp.eq_two_or_odd'.resolve_right fun hpodd => hodd ⟨_, hp, hpodd, hpm⟩
    have hk : 3 ≤ m.primeFactorsList.length := by
      by_contra h
      have hle : 2 ^ m.primeFactorsList.length ≤ (2 : ℕ) ^ 2 :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [hpow]
    exact h2 _ hk

end OMA.R_oeis_a083339_R1_H1_R1
