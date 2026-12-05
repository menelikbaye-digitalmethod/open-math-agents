import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R2

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2

def H1 : Prop :=
  ∀ a : ℕ, 4 ≤ a → 1 < ordCompl[2] a →
    3 ≤ ordCompl[2] a ∧ Odd (ordCompl[2] a) ∧
    (2 ^ (2 ^ a.factorization 2) + 1) ∣ (2 ^ a + 1) ∧
    Odd ((2 ^ a + 1) / (2 ^ (2 ^ a.factorization 2) + 1))

def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    Odd c ∧ ∀ p ∈ R, p.Prime ∧ 3 ≤ p ∧ 2 ≤ n.factorization p

def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    let a := n.factorization 2
    let Q := (2 ^ a + 1) / (2 ^ (2 ^ a.factorization 2) + 1)
    4 ≤ S.card → R.Nonempty → 4 ≤ a → 1 < ordCompl[2] a →
    3 ≤ ordCompl[2] a → Odd (ordCompl[2] a) →
    (2 ^ (2 ^ a.factorization 2) + 1) ∣ (2 ^ a + 1) → Odd Q →
    Odd c → (∀ p ∈ R, p.Prime ∧ 3 ≤ p ∧ 2 ≤ n.factorization p) →
    Nat.gcd c Q ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2.H2 := by
  intro h1 h2 h3
  obtain ⟨B, hB⟩ := h3
  refine ⟨B, ?_⟩
  intro n hn S R c a hS hR ha hm
  obtain ⟨hm3, hmo, hdvd, hqo⟩ := h1 a ha hm
  obtain ⟨hco, hRp⟩ := h2 n hn
  exact hB n hn hS hR ha hm hm3 hmo hdvd hqo hco hRp

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R2
