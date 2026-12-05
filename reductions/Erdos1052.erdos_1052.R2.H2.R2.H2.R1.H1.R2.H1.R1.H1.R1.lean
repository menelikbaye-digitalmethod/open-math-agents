import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H1_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R2.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R2.H1.R1.H1
-- Credit: @John-A-McMahon

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H1_R1_H1_R1

/-- Prime support of the unitary balance: every prime factor of 1 + p (p in S)
divides 2 * b or lies in S. -/
def H1 : Prop :=
  ∀ (u b : ℕ) (S : Finset ℕ) (p t : ℕ), (∀ s ∈ S, s.Prime) →
    u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
    p ∈ S → t.Prime → t ∣ 1 + p → t ∣ 2 * b ∨ t ∈ S

/-- Rigid case: the only odd prime factor of 1 + p is the grandchild g. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → Even a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      ∀ q ∈ S, 3 < q → q ∣ 2 ^ a + 1 → q % 4 = 1 → (1 + q).factorization 2 = 1 →
      ∀ p r : ℕ, p ∈ S → r ∈ S → p < r → r < q →
      ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      p * r ∣ 1 + q →
      ∀ g ∈ S, g.Prime → c < g → g ∣ 1 + p → ¬ g ∣ 2 ^ a + 1 →
      g ≠ q → g ≠ p → g ≠ r → (∀ s ∈ S.erase p, ¬ g ∣ 1 + s) →
      (∀ t : ℕ, t.Prime → t ∣ 1 + p → t = 2 ∨ t = g) →
      g ≤ B

/-- Branching case: 1 + p has a second odd prime factor t, which divides c or lies in S. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → Even a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      ∀ q ∈ S, 3 < q → q ∣ 2 ^ a + 1 → q % 4 = 1 → (1 + q).factorization 2 = 1 →
      ∀ p r : ℕ, p ∈ S → r ∈ S → p < r → r < q →
      ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      p * r ∣ 1 + q →
      ∀ g ∈ S, g.Prime → c < g → g ∣ 1 + p → ¬ g ∣ 2 ^ a + 1 →
      g ≠ q → g ≠ p → g ≠ r → (∀ s ∈ S.erase p, ¬ g ∣ 1 + s) →
      ∀ t : ℕ, t.Prime → t ∣ 1 + p → t ≠ 2 → t ≠ g → (t ∣ c ∨ t ∈ S) →
      g ≤ B

theorem odd_prime_dvd_of_dvd_two_mul {t a c : ℕ} (ht : t.Prime) (ht2 : t ≠ 2)
    (h : t ∣ 2 * (2 ^ a * c)) : t ∣ c := by
  have h2 : ¬ t ∣ 2 := fun hd => ht2 ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp hd)
  have h2a : ¬ t ∣ 2 ^ a := fun hd => h2 (ht.dvd_of_dvd_pow hd)
  exact ((ht.dvd_mul.mp ((ht.dvd_mul.mp h).resolve_left h2)).resolve_left h2a)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H1_R1.H1 := by
  intro h1 h2 h3 c hc hpow
  obtain ⟨B2, hB2⟩ := h2 c hc hpow
  obtain ⟨B3, hB3⟩ := h3 c hc hpow
  refine ⟨max B2 B3, ?_⟩
  intro a S b u ha hae hcard hsub hS hbal q hqS hq3 hqa hq4 hq2 p r hpS hrS hpr hrq hpa hra
    huniq hprq g hgS hg hcg hgp hga hgq hgp' hgr hguniq
  refine le_trans (min_le_right _ _) ?_
  by_cases hA : ∀ t : ℕ, t.Prime → t ∣ 1 + p → t = 2 ∨ t = g
  · exact le_trans (hB2 a S ha hae hcard hsub hS hbal q hqS hq3 hqa hq4 hq2 p r hpS hrS hpr hrq
      hpa hra huniq hprq g hgS hg hcg hgp hga hgq hgp' hgr hguniq hA) (le_max_left _ _)
  · push_neg at hA
    obtain ⟨t, ht, htp, ht2, htg⟩ := hA
    have hor := h1 u b S p t (fun s hs => (hS s hs).1) hbal hpS ht htp
    have hor' : t ∣ c ∨ t ∈ S := by
      rcases hor with h | h
      · exact Or.inl (odd_prime_dvd_of_dvd_two_mul ht ht2 h)
      · exact Or.inr h
    exact le_trans (hB3 a S ha hae hcard hsub hS hbal q hqS hq3 hqa hq4 hq2 p r hpS hrS hpr hrq
      hpa hra huniq hprq g hgS hg hcg hgp hga hgq hgp' hgr hguniq t ht htp ht2 htg hor')
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H1_R1_H1_R1
