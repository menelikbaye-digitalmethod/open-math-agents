import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R3

open scoped BigOperators

def H1 : Prop :=
  ∀ c : ℕ, Odd c → ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2 ^ a * c
    let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    5 ≤ a → S ⊆ Finset.Icc 3 u →
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
    (∑ t ∈ S, (1 + t).factorization 2) ≤ a + 1 ∧ S.card ≤ a + 1

def H2 : Prop :=
  ∀ c : ℕ, Odd c → ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2 ^ a * c
    let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    5 ≤ a → S ⊆ Finset.Icc 3 u →
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
    ∀ t ∈ S, c + 1 < t → t ∣ 2 ^ a + 1 ∨ ∃ y ∈ S, t ∣ 1 + y

def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (∑ t ∈ S, (1 + t).factorization 2) ≤ a + 1 → S.card ≤ a + 1 →
      (∀ t ∈ S, c + 1 < t → t ∣ 2 ^ a + 1 ∨ ∃ y ∈ S, t ∣ 1 + y) →
      a % 4 = 2 →
      ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 2 ^ a + 1 → p ∈ S → r ∈ S → p ≠ r →
      min p r ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3.H2 := by
  intro h1 h2 h3 c hc hpow
  obtain ⟨B, hB⟩ := h3 c hc hpow
  refine ⟨B, ?_⟩
  intro a S b u ha hS4 hsub hS hbal hcond p r hp hr hdvd hpS hrS hne
  obtain ⟨hsum, hcardS⟩ := h1 c hc a S ha hsub hS hbal
  have hsrc := h2 c hc a S ha hsub hS hbal
  exact hB a S ha hS4 hsub hS hbal hsum hcardS hsrc hcond p r hp hr hdvd hpS hrS hne

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R3
