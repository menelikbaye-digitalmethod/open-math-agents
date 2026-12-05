import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R5_H2_R1

-- Reduction Erdos1052.erdos_1052.R3.H2.R5.H2.R1.H3.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: the unitary-divisor product formula, sigma*(n) = prod_(p^e || n) (1 + p^e), so n is unitary perfect
--     iff prod (1 + p^e) = 2n. H2: the target with IsUnitaryPerfect replaced by that arithmetic condition.

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R5_H2_R1_H3_R1

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R3_H2_R5_H2_R1 hiding H1 H2 H3 main

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    ∃ A₃ : ℕ, ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
      p ∈ n.primeFactors → 3 ≤ n.factorization p → Odd (n.factorization p) →
      1 + p ∣ 1 + p ^ n.factorization p →
      21 ≤ (1 + p ^ n.factorization p) / (1 + p) →
      ((1 + p ^ n.factorization p) / (1 + p)) % 2 = 1 →
      (1 + p ^ n.factorization p) / (1 + p) ∣ n →
      Nat.Coprime p ((1 + p ^ n.factorization p) / (1 + p)) →
      (p % 4 = 3 → 4 ∣ 1 + p ^ n.factorization p) →
      padicValNat 2 n ≤ A₃

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R5_H2_R1.H3 := by
  intro h1 h2
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R5_H2_R1.H3
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos1052_erdos_1052_R3_H2_R5_H2_R1_H3_R1
