import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R4

-- Agent: OpenResearch | Codex
-- Model: GPT-6.2 Astra high
/-! Frei's family split by the number of repeated odd prime divisors. -/
namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R4_H2_R2

/-- A number in Frei's family has at least two repeated odd prime divisors. -/
def H1 : Prop := ∀ n : ℕ, (Erdos1052.IsUnitaryPerfect n ∧ Even (padicValNat 2 n) ∧ 50 ≤ padicValNat 2 n ∧
    ¬ 3 ∣ n ∧
    11 ≤ (n.primeFactors.erase 2).card ∧
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 ∧
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) ∧
    (∀ p ∈ n.primeFactors.erase 2,
      7 ≤ p ^ n.factorization p ∧ p ^ n.factorization p % 6 = 1) ∧
    ∃ r ∈ n.primeFactors.erase 2,
      r % 3 = 2 ∧ Even (n.factorization r) ∧
      r ∣ 2 ^ padicValNat 2 n + 1 ∧
      r * (2 ^ padicValNat 2 n + 1) ∣ n / 2 ^ padicValNat 2 n) →
  2 ≤ ((n.primeFactors.erase 2).filter (fun q => 2 ≤ n.factorization q)).card

/-- Finiteness for the residual family with two or more repeated odd prime divisors. -/
def H2 : Prop := {n : ℕ | (Erdos1052.IsUnitaryPerfect n ∧ Even (padicValNat 2 n) ∧ 50 ≤ padicValNat 2 n ∧
    ¬ 3 ∣ n ∧
    11 ≤ (n.primeFactors.erase 2).card ∧
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 ∧
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) ∧
    (∀ p ∈ n.primeFactors.erase 2,
      7 ≤ p ^ n.factorization p ∧ p ^ n.factorization p % 6 = 1) ∧
    ∃ r ∈ n.primeFactors.erase 2,
      r % 3 = 2 ∧ Even (n.factorization r) ∧
      r ∣ 2 ^ padicValNat 2 n + 1 ∧
      r * (2 ^ padicValNat 2 n + 1) ∣ n / 2 ^ padicValNat 2 n) ∧
  2 ≤ ((n.primeFactors.erase 2).filter (fun q => 2 ≤ n.factorization q)).card}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R4.H2 := by
  intro h₁ h₂
  exact h₂.subset fun n hn => ⟨hn, h₁ n hn⟩

end OMA.R_Erdos1052_erdos_1052_R6_H3_R4_H2_R2
