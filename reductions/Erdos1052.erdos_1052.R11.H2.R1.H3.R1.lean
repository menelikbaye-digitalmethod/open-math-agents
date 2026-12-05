import OMAReductions.R_Erdos1052_erdos_1052_R11_H2_R1

-- Reduction Erdos1052.erdos_1052.R11.H2.R1.H3.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: the unitary-divisor product formula, sigma*(n) = prod_(p^e || n) (1 + p^e), so n is unitary perfect
--     iff prod (1 + p^e) = 2n. H2: the target with IsUnitaryPerfect replaced by that arithmetic condition.

namespace OMA.R_Erdos1052_erdos_1052_R11_H2_R1_H3_R1

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R11_H2_R1 hiding H1 H2 H3 main

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  ∃ A₃ : ℕ, ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    ¬ 5 ∣ n → 4 ≤ n.factorization 2 → n.factorization 2 % 4 ≠ 2 →
    1 + 2 ^ n.factorization 2 ∣ n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 5 ≠ 4) →
    (∀ p ∈ n.primeFactors, p % 5 = 4 →
      Even (n.factorization p) ∧ (1 + p ^ n.factorization p) % 8 = 2) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → (p % 5 = 2 ∨ p % 5 = 3) →
      n.factorization p % 4 ≠ 2) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 →
      p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7) →
    n.factorization 2 ≤ A₃

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R11_H2_R1.H3 := by
  intro h1 h2
  unfold OMA.R_Erdos1052_erdos_1052_R11_H2_R1.H3
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos1052_erdos_1052_R11_H2_R1_H3_R1
