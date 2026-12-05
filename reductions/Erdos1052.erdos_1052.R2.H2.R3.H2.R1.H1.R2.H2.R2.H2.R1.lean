import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R2_H2_R2

/-!
Bound the seed exponent separately by parity. Even exponents enjoy extra
mod‑4 rigidity on prime shifts; odd exponents force 3 to divide 2^a + 1.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R2_H2_R2_H2_R1

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ A : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      Even a → 5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a ≤ A

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ A : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      Odd a → 5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R2_H2_R2.H2 := by
  intro hEven hOdd c hc hcf
  obtain ⟨Aeven, hEven'⟩ := hEven c hc hcf
  obtain ⟨Aodd, hOdd'⟩ := hOdd c hc hcf
  refine ⟨max Aeven Aodd, ?_⟩
  intro a S b u ha5 hcard hsub hp bal
  rcases Nat.even_or_odd a with ha | ha
  · exact le_trans (hEven' a S ha ha5 hcard hsub hp bal) (Nat.le_max_left _ _)
  · exact le_trans (hOdd' a S ha ha5 hcard hsub hp bal) (Nat.le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R2_H2_R2_H2_R1