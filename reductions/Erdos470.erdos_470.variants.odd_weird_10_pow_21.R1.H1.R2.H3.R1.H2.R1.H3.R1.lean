import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1

/-!
Split the seven-prime case containing 11 by the exponent of 3 and by the
least prime divisor above 11.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ (n : ℕ), n < 10 ^ 21 → Odd n → Nat.Abundant n →
    (∀ d ∈ Nat.properDivisors n, Nat.Deficient d) →
    Finset.card (Nat.primeFactors n) = 7 → ¬ 5 ∣ n → ¬ 7 ∣ n → 11 ∣ n →
    Nat.factorization n 3 = 2 → 13 ∣ n → Nat.Pseudoperfect n

def H2 : Prop :=
  ∀ (n : ℕ), n < 10 ^ 21 → Odd n → Nat.Abundant n →
    (∀ d ∈ Nat.properDivisors n, Nat.Deficient d) →
    Finset.card (Nat.primeFactors n) = 7 → ¬ 5 ∣ n → ¬ 7 ∣ n → 11 ∣ n →
    3 ≤ Nat.factorization n 3 → 13 ∣ n → Nat.Pseudoperfect n

def H3 : Prop :=
  ∀ (n : ℕ), n < 10 ^ 21 → Odd n → Nat.Abundant n →
    (∀ d ∈ Nat.properDivisors n, Nat.Deficient d) →
    Finset.card (Nat.primeFactors n) = 7 → ¬ 5 ∣ n → ¬ 7 ∣ n → 11 ∣ n →
    3 ≤ Nat.factorization n 3 → ¬ 13 ∣ n → 17 ∣ n → Nat.Pseudoperfect n

def H4 : Prop :=
  ∀ (n : ℕ), n < 10 ^ 21 → Odd n → Nat.Abundant n →
    (∀ d ∈ Nat.properDivisors n, Nat.Deficient d) →
    Finset.card (Nat.primeFactors n) = 7 → ¬ 5 ∣ n → ¬ 7 ∣ n → 11 ∣ n →
    3 ≤ Nat.factorization n 3 → ¬ 13 ∣ n → ¬ 17 ∣ n → 19 ∣ n → Nat.Pseudoperfect n

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 n hn ho ha hd hc he hn5 hn7 h11 hsmall h13at2
  by_cases htwo : Nat.factorization n 3 = 2
  · exact h1 n hn ho ha hd hc hn5 hn7 h11 htwo (h13at2 htwo)
  · have hthree : 3 ≤ Nat.factorization n 3 := by omega
    by_cases h13 : 13 ∣ n
    · exact h2 n hn ho ha hd hc hn5 hn7 h11 hthree h13
    · by_cases h17 : 17 ∣ n
      · exact h3 n hn ho ha hd hc hn5 hn7 h11 hthree h13 h17
      · obtain ⟨p, hp, hpn⟩ := hsmall
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with hp | hp | hp
        · exact (h13 (hp ▸ hpn)).elim
        · exact (h17 (hp ▸ hpn)).elim
        · exact h4 n hn ho ha hd hc hn5 hn7 h11 hthree h13 h17 (hp ▸ hpn)

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H3_R1
