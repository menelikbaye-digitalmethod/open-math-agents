import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R3

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2

def H1 : Prop :=
  ∀ n Q : ℕ,
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    Nat.gcd (∏ p ∈ R, p ^ n.factorization p) Q =
      ∏ p ∈ R, Nat.gcd (p ^ n.factorization p) Q

def H2 : Prop :=
  ∀ a : ℕ, 4 ≤ a → 1 < ordCompl[2] a →
    5 ≤ a ∧ 3 ≤ (2 ^ a + 1) / (2 ^ (2 ^ a.factorization 2) + 1)

def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    let Q := (2 ^ a + 1) / (2 ^ (2 ^ a.factorization 2) + 1)
    4 ≤ S.card → R.Nonempty → 5 ≤ a → 1 < ordCompl[2] a → 3 ≤ Q →
    ∏ p ∈ R, Nat.gcd (p ^ n.factorization p) Q ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2.H2 := by
  intro h1 h2 h3
  obtain ⟨B, hB⟩ := h3
  refine ⟨B, ?_⟩
  intro n hn S R c a hS hR ha hm
  obtain ⟨ha5, hq3⟩ := h2 a ha hm
  have hgcd := h1 n ((2 ^ a + 1) / (2 ^ (2 ^ a.factorization 2) + 1))
  dsimp only [c, R]
  rw [hgcd]
  exact hB n hn hS hR ha5 hm hq3

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R3
