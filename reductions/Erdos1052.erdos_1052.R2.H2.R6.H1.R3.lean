import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6

-- Reduction Erdos1052.erdos_1052.R2.H2.R6.H1.R3 of step Erdos1052.erdos_1052.R2.H2.R6.H1
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3

/-- Only finitely many primes can divide exponents of completions of a fixed core. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    3 ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) →
    1 / 100 < (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) →
    ∃ P : Finset ℕ, ∀ (a : ℕ) (S : Finset ℕ), 5 ≤ a → 4 ≤ S.card →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      ((2 ^ a + 1) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p →
      a.primeFactors ⊆ P

/-- At each individual prime there is a prime power excluded from all exponents. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    3 ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) →
    1 / 100 < (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) →
    ∀ r : ℕ, r.Prime → ∃ k : ℕ, ∀ (a : ℕ) (S : Finset ℕ), 5 ≤ a → 4 ≤ S.card →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      ((2 ^ a + 1) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p →
      ¬ r ^ k ∣ a

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R6.H1 := by
  classical
  intro support depth c hc hpow hthree hmass
  obtain ⟨P, hP⟩ := support c hc hpow hthree hmass
  let K (r : ℕ) := if h : r.Prime then (depth c hc hpow hthree hmass r h).choose else 0
  apply (Set.finite_Iic (∏ r ∈ P, r ^ K r)).subset
  rintro a ⟨ha, S, hcard, _, hp, hbal⟩
  rw [FixedCoreIsolatedThree.sigma_power_two_times (by omega : 0 < a) hc hc.pos.ne'] at hbal
  have hsub := hP a S ha hcard hp hbal
  have hd (r : ℕ) (hr : r ∈ a.primeFactors) : r ^ a.factorization r ∣ r ^ K r := by
    have prime := Nat.prime_of_mem_primeFactors hr
    have hex := depth c hc hpow hthree hmass r prime
    have h := hex.choose_spec a S ha hcard hp hbal
    have hlt := lt_of_not_ge (fun hle => h ((prime.pow_dvd_iff_le_factorization (by omega : a ≠ 0)).mpr hle))
    exact pow_dvd_pow _ (by simpa [K, prime] using hlt.le)
  have hdiv := (Finset.prod_dvd_prod_of_dvd _ _ hd).trans
    (Finset.prod_dvd_prod_of_subset a.primeFactors P (fun r => r ^ K r) hsub)
  rw [OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self (by omega : a ≠ 0)] at hdiv
  have hpos : 0 < ∏ r ∈ P, r ^ K r := Finset.prod_pos fun r hr => by
    by_cases h : r.Prime
    · exact pow_pos h.pos _
    · simp [K, h]
  exact Nat.le_of_dvd hpos hdiv

end OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3
