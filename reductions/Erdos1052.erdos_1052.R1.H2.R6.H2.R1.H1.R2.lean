import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H1_R2

/-- For odd prime q, the alternating geometric quotient of x^q + 1 by x + 1
has q-adic valuation one when q divides x^q + 1. It exceeds q for x ≥ 3.
Any other prime divisor of the quotient gives x multiplicative order 2q. -/
def H1 : Prop :=
  ∀ x q : ℕ, 3 ≤ x → Odd x → q.Prime → q ≠ 2 → q ∣ 1 + x ^ q →
    ∃ p : ℕ, p.Prime ∧ 2 * q ∣ p - 1 ∧ q ^ 2 * p ∣ 1 + x ^ q

/-- Bound the seed valuation in the presence of a prime power r^q and
a repeated prime q accompanied by a prime one modulo 2q. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Nat.Coprime (padicValNat 2 n) (2 ^ padicValNat 2 n + 1) →
    ∀ r q p : ℕ, r.Prime → r ≠ 2 → q.Prime → q ≠ 2 → p.Prime →
    2 * q ∣ p - 1 → r ^ q ∣ n → q ^ 2 * p ∣ n → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1.H1 := by
  rintro h ⟨A, hA⟩
  refine ⟨A, ?_⟩
  intro n hn hc q hq hq2 r hr hr2 hd he
  have hprime := Nat.prime_of_mem_primeFactors hr
  have hpos := hprime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
  obtain ⟨k, hk⟩ := he
  have hk0 : k ≠ 0 := by rintro rfl; simp [hk] at hpos
  have hr3 : 3 ≤ r := by have := hprime.two_le; omega
  have hx : 3 ≤ r ^ k := hr3.trans (le_self_pow₀ (by omega) hk0)
  have hpow : (r ^ k) ^ q = r ^ n.factorization r := by rw [← pow_mul, hk, Nat.mul_comm]
  obtain ⟨p, hp, hpmod, hdvd⟩ := h _ _ hx ((hprime.odd_of_ne_two hr2).pow) hq hq2
    (hpow ▸ hd)
  rw [hpow] at hdvd
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hpmod
  have hprod := Finset.dvd_prod_of_mem (fun t => 1 + t ^ n.factorization t) hr
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at hprod
  have hcop := (((Nat.coprime_primes hq Nat.prime_two).mpr hq2).pow_left 2).mul_left ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)
  apply hA n hn hc r q p hprime hr2 hq hq2 hp hpmod
  · exact (pow_dvd_pow r (hk ▸ Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero hk0))).trans
      (Nat.ordProj_dvd n r)
  · exact hcop.dvd_of_dvd_mul_left (hdvd.trans hprod)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H1_R2
