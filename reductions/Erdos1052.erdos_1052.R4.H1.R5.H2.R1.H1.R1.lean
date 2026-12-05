import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R5_H2_R1

-- Reduction Erdos1052.erdos_1052.R4.H1.R5.H2.R1.H1.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: the unitary-divisor product formula, sigma*(n) = prod_(p^e || n) (1 + p^e), so n is unitary perfect
--     iff prod (1 + p^e) = 2n. H2: the target with IsUnitaryPerfect replaced by that arithmetic condition.

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R5_H2_R1_H1_R1

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R4_H1_R5_H2_R1 hiding H1 H2 H3 main

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  ∃ K₁ : ℕ, ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    let S_Mers := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ 1 + p = 2 ^ (1 + p).factorization 2)
    let S_Comp1 := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ 1 + p ≠ 2 ^ (1 + p).factorization 2 ∧ p % 4 = 1)
    let S_Comp3 := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ 1 + p ≠ 2 ^ (1 + p).factorization 2 ∧ p % 4 = 3)
    1 ≤ n.factorization 2 →
    (∀ p ∈ S_Mers, 2 ≤ (1 + p).factorization 2 ∧ ((1 + p).factorization 2).Prime ∧
      p = 2 ^ (1 + p).factorization 2 - 1) →
    S_Mers.card * (S_Mers.card + 3) ≤ 2 * (n.factorization 2 + 1) →
    (∑ p ∈ S_Mers, (1 + p).factorization 2) + S_Comp1.card + 2 * S_Comp3.card ≤
      n.factorization 2 + 1 →
    S_Mers.card ≤ K₁

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R5_H2_R1.H1 := by
  intro h1 h2
  unfold OMA.R_Erdos1052_erdos_1052_R4_H1_R5_H2_R1.H1
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos1052_erdos_1052_R4_H1_R5_H2_R1_H1_R1
