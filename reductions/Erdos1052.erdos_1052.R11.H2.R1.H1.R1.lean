import OMAReductions.R_Erdos1052_erdos_1052_R11_H2_R1

-- Reduction Erdos1052.erdos_1052.R11.H2.R1.H1.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: the unitary-divisor product formula, sigma*(n) = prod_(p^e || n) (1 + p^e), so n is unitary perfect
--     iff prod (1 + p^e) = 2n. H2: the target with IsUnitaryPerfect replaced by that arithmetic condition.

namespace OMA.R_Erdos1052_erdos_1052_R11_H2_R1_H1_R1

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R11_H2_R1 hiding H1 H2 H3 main

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    5 ∣ n → Odd (n.factorization 5) → 30 ∣ n →
    (1 + 5 ^ n.factorization 5) % 4 = 2 →
    3 ∣ (1 + 5 ^ n.factorization 5) / 2 →
    (1 + 5 ^ n.factorization 5) / 2 ∣ n →
    1 + 2 ^ n.factorization 2 ∣ n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 →
    n.factorization 2 ≤ A₁

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R11_H2_R1.H1 := by
  intro h1 h2
  unfold OMA.R_Erdos1052_erdos_1052_R11_H2_R1.H1
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos1052_erdos_1052_R11_H2_R1_H1_R1
