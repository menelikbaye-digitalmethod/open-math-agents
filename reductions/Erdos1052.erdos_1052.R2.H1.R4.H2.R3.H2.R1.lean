import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R3

-- Reduction Erdos1052.erdos_1052.R2.H1.R4.H2.R3.H2.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: the unitary-divisor product formula, sigma*(n) = prod_(p^e || n) (1 + p^e), so n is unitary perfect
--     iff prod (1 + p^e) = 2n. H2: the target with IsUnitaryPerfect replaced by that arithmetic condition.

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R3_H2_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R3 hiding H1 H2 main

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  ∀ K : ℕ, ∃ V : ℕ, ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p ∧ Odd (n.factorization p))
    4 ≤ S.card → 4 ≤ n.factorization 2 → (∀ p ∈ R, p ≤ K) →
    ∀ q ∈ R, (∏ p ∈ n.primeFactors \ R, (1 + p ^ n.factorization p)).factorization q ≤ V

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R3.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R3.H2
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R3_H2_R1
