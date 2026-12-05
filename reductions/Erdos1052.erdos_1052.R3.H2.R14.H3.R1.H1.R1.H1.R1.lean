import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R3.H2.R14.H3.R1.H1.R1.H1.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: the unitary-divisor product formula, sigma*(n) = prod_(p^e || n) (1 + p^e), so n is unitary perfect
--     iff prod (1 + p^e) = 2n. H2: the target with IsUnitaryPerfect replaced by that arithmetic condition.

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H1_R1_H1_R1

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H1_R1 hiding H1 H2 main

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  ∃ A₁ : ℕ, ∀ n P r : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    let a := padicValNat 2 n
    P ∈ n.primeFactors → 5 ≤ P → P % 4 = 1 → (∀ q ∈ n.primeFactors, q ≤ P) →
    n.factorization P = 1 →
    r ∈ n.primeFactors → 3 ≤ r → r < P → 2 ≤ n.factorization r → Even (n.factorization r) →
    P ∣ (1 + r ^ n.factorization r) / 2 →
    ((1 + r ^ n.factorization r) / 2) % 2 = 1 →
    (1 + r ^ n.factorization r) / 2 ∣ n →
    Nat.Coprime r ((1 + r ^ n.factorization r) / 2) →
    3 ≤ (1 + P) / 2 → ((1 + P) / 2) % 2 = 1 → (1 + P) / 2 ∣ n → Nat.Coprime P ((1 + P) / 2) →
    (∃ q ∈ n.primeFactors, 3 ≤ q ∧ 2 * q ≤ P + 1 ∧ q ∣ (1 + P) / 2) →
    1 ≤ a → 2 ^ a + 1 ∣ n → a ≤ A₁

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H1_R1.H1 := by
  intro h1 h2
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H1_R1.H1
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H1_R1_H1_R1
