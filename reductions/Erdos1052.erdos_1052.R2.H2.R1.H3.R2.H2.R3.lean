import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R3

open scoped BigOperators

def H1 : Prop :=
  ∀ c : ℕ, Odd c → ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2 ^ a * c
    let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    5 ≤ a → S ⊆ Finset.Icc 3 u →
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
    let M := S.filter (fun t => ordCompl[2] (1 + t) = 1)
    M.card * (M.card + 3) ≤ 2 * (a + 1)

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
    2 ≤ c.primeFactors.card →
    (¬ (¬ 7 ∣ c ∧ ¬ 13 ∣ c ∧ 91 ∣ ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p))) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let MF := S.filter (fun t => ordCompl[2] (1 + t) = 1)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      MF.card * (MF.card + 3) ≤ 2 * (a + 1) →
      (∀ t ∈ S, c + 1 < t → t ∣ 2 ^ a + 1 ∨ ∃ y ∈ S, t ∣ 1 + y) →
      ∀ p ∈ S, ∃ n ≤ L, (fun q : ℕ => ordCompl[2] (1 + q))^[n] p ∉ S

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2.H2 := by
  intro h1 h2 h3 c hc hpow hcard h91
  obtain ⟨L, hB⟩ := h3 c hc hpow hcard h91
  refine ⟨L, ?_⟩
  intro a S b u ha hS4 hsub hS hbal
  have htri := h1 c hc a S ha hsub hS hbal
  have hsrc := h2 c hc a S ha hsub hS hbal
  exact hB a S ha hS4 hsub hS hbal htri hsrc

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R3
