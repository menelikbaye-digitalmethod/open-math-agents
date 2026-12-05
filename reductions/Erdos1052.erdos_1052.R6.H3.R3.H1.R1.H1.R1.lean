import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R3_H1_R1

-- Reduction Erdos1052.erdos_1052.R6.H3.R3.H1.R1.H1.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: the unitary-divisor product formula, sigma*(n) = prod_(p^e || n) (1 + p^e), so n is unitary perfect
--     iff prod (1 + p^e) = 2n. H2: the target with IsUnitaryPerfect replaced by that arithmetic condition.

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H1_R1_H1_R1

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H1_R1 hiding H1 H2 main

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    50 ≤ n.factorization 2 → n.factorization 2 % 4 = 2 →
    ¬ 3 ∣ n → 25 ∣ n → n.factorization 5 % 4 = 2 →
    13 ∣ n → 13 ∣ (1 + 5 ^ n.factorization 5) / 2 →
    (1 + 5 ^ n.factorization 5) / 2 ∣ n →
    Nat.Coprime ((1 + 5 ^ n.factorization 5) / 2) 30 →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 6 = 1) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p % 3 = 2 →
      Even (n.factorization p) ∧ (1 + p ^ n.factorization p) % 8 = 2) →
    (∀ q : ℕ, q.Prime → q ∣ (1 + 5 ^ n.factorization 5) / 2 →
      q ∈ n.primeFactors ∧ q % 4 = 1 ∧ 13 ≤ q) →
    (∃ r ∈ n.primeFactors, r ∣ 1 + 2 ^ n.factorization 2 ∧ r % 4 = 1 ∧ 13 ≤ r) →
    n.factorization 2 ≤ A₁

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H1_R1.H1 := by
  intro h1 h2
  unfold OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H1_R1.H1
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H1_R1_H1_R1
