import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R6.H2.R1.H1.R2 of step Erdos1052.erdos_1052.R2.H2.R6.H2.R1.H1
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H1_R2

def H1 : Prop :=
  ∀ a c : ℕ, 5 ≤ a → Odd c →
    (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) ≤ 1 / 100 →
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
        (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p → 3 ∈ S

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ¬ 3 ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) →
    (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) ≤ 1 / 100 →
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             5 ≤ a ∧ (8 ∣ a ∨ (2 ∣ a ∧ ¬ 4 ∣ a ∧ ¬ 5 ∣ a)) ∧
               ∃ S : Finset ℕ, 3 ∈ S ∧ (∃ q ∈ S, 3 ∣ (1 + q)) ∧ 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
                 (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
                 u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1.H1 := by
  intro hforce hfinite c hc hp hcore hmass
  apply (hfinite c hc hp hcore hmass).subset
  rintro a ⟨ha, hclass, S, hcard, hsub, hpr, heq⟩
  have hmem := hforce a c ha hc hp hmass S hpr heq
  refine ⟨ha, hclass, S, hmem, ?_, hcard, hsub, hpr, heq⟩
  have heven : 2 ∣ a := by rcases hclass with h | h <;> omega
  obtain ⟨k, hk⟩ := heven
  have hseed : ¬ 3 ∣ 2 ^ a + 1 := by
    rw [hk, pow_mul]
    have hmod : ((2 : ℕ) ^ 2) ^ k ≡ 1 [MOD 3] := by
      simpa using (show (2 : ℕ) ^ 2 ≡ 1 [MOD 3] by decide).pow k
    change _ % 3 = 1 at hmod
    omega
  have hd := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : ℕ => p) hmem)
    (2 * (2 ^ a * c))
  rw [← heq, FixedCoreIsolatedThree.sigma_power_two_times (by omega : 0 < a) hc hc.pos.ne'] at hd
  have hprod := (Nat.prime_three.dvd_mul.mp hd).resolve_left
    (fun h => ((Nat.prime_three.dvd_mul.mp h).resolve_left hseed |> hcore))
  exact (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp hprod

end OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H1_R2
