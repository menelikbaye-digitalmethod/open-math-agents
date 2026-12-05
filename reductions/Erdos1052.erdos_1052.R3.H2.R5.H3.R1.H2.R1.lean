import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R5_H3_R1

-- Reduction Erdos1052.erdos_1052.R3.H2.R5.H3.R1.H2.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: the unitary-divisor product formula, sigma*(n) = prod_(p^e || n) (1 + p^e), so n is unitary perfect
--     iff prod (1 + p^e) = 2n. H2: the target with IsUnitaryPerfect replaced by that arithmetic condition.

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R5_H3_R1_H2_R1

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R3_H2_R5_H3_R1 hiding H1 H2 main

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  ∃ B₁ : ℕ, ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) → 7 ≤ padicValNat 2 n →
    ∑ p ∈ (((n.primeFactors.erase 2).erase 3).filter (fun p => 2 ≤ n.factorization p)).filter
      (fun p => B₁ < p), (p : ℝ)⁻¹ ≤ 1 / 50

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R5_H3_R1.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R5_H3_R1.H2
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos1052_erdos_1052_R3_H2_R5_H3_R1_H2_R1
