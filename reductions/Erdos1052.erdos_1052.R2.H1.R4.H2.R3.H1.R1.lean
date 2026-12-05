import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R3

-- Reduction Erdos1052.erdos_1052.R2.H1.R4.H2.R3.H1.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: the unitary-divisor product formula, sigma*(n) = prod_(p^e || n) (1 + p^e), so n is unitary perfect
--     iff prod (1 + p^e) = 2n. H2: the target with IsUnitaryPerfect replaced by that arithmetic condition.

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R3_H1_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R3 hiding H1 H2 main

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p ∧ Odd (n.factorization p))
    4 ≤ S.card → 4 ≤ n.factorization 2 →
    ∀ q ∈ R, (∃ p ∈ n.primeFactors,
      (p ∉ R ∨ p < q) ∧ q ∣ 1 + p ^ n.factorization p) → q ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R3.H1 := by
  intro h1 h2
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R3.H1
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R3_H1_R1
