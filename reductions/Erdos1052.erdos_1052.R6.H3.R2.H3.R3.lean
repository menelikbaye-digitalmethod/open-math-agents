import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R2

-- Agent: OpenResearch | Codex
-- Model: GPT-6.2 Astra high
/-! Constraints on the repeated prime divisors in the branch of Frei's family with five absent. -/
namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R3

/-- The repeated odd prime divisors carry a minimum Euler product and include at least three primes. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ∣ padicValNat 2 n →
    50 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) →
    ¬ 5 ∣ n →
    (∃ q : ℕ, q.Prime ∧ 17 ≤ q ∧ q % 12 = 5 ∧ q ∣ 2 ^ padicValNat 2 n + 1 ∧
      q ^ 2 ∣ n ∧ Even (n.factorization q)) →
    let S := (n.primeFactors.erase 2).filter (fun p => 2 ≤ n.factorization p)
    let E := ∏ p ∈ S, (p:ℚ) / ((p:ℚ)-1)
    11/9 < E ∧ (7 ∈ S → 27/20 < E) ∧ 3 ≤ S.card

/-- Bound the two-adic valuation in the remaining family satisfying the Euler-product constraints. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ∣ padicValNat 2 n →
    50 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) →
    ¬ 5 ∣ n →
    (∃ q : ℕ, q.Prime ∧ 17 ≤ q ∧ q % 12 = 5 ∧ q ∣ 2 ^ padicValNat 2 n + 1 ∧
      q ^ 2 ∣ n ∧ Even (n.factorization q)) →
    (let S := (n.primeFactors.erase 2).filter (fun p => 2 ≤ n.factorization p)
      let E := ∏ p ∈ S, (p:ℚ) / ((p:ℚ)-1)
      11/9 < E ∧ (7 ∈ S → 27/20 < E) ∧ 3 ≤ S.card) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R2.H3 := by
  intro h₁ h₂
  obtain ⟨A,hA⟩ := h₂
  exact ⟨A,fun n hn hd ha hm h5 hq => hA n hn hd ha hm h5 hq (h₁ n hn hd ha hm h5 hq)⟩

end OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R3
