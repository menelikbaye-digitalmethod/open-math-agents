import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R16

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R2

-- With bounded support, the exact unitary divisor equation has only
-- finitely many possible binary exponents, for any fixed odd core.
def H1 : Prop :=
  ∀ c K : ℕ, Odd c →
    {a : ℕ | let b := 2^a*c
             let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
             ∃ S : Finset ℕ, S.card ≤ K ∧ (∀ p ∈ S, p.Prime ∧ ¬p∣b) ∧
               u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p}.Finite

-- Bound the number of simple prime factors uniformly in the binary exponent.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7 →
    ∃ K : ℕ, ∀ a : ℕ, 5 ≤ a →
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      ∀ S : Finset ℕ, 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬p∣b) →
        u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p → S.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R16.H1 := by
  intro hfin hbound c hodd hpower hcore
  obtain ⟨K, hK⟩ := hbound c hodd hpower hcore
  apply (hfin c K hodd).subset
  intro a ha
  obtain ⟨ha, S, hcard, hsub, hpr, heq⟩ := ha
  exact ⟨S, hK a ha S hcard hsub hpr heq, hpr, heq⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R2
