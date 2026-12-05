import OMAReductions.R_Erdos1052_erdos_1052_R10_H2_R1

-- Reduction Erdos1052.erdos_1052.R10.H2.R1.H3.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: the unitary-divisor product formula, sigma*(n) = prod_(p^e || n) (1 + p^e), so n is unitary perfect
--     iff prod (1 + p^e) = 2n. H2: the target with IsUnitaryPerfect replaced by that arithmetic condition.

namespace OMA.R_Erdos1052_erdos_1052_R10_H2_R1_H3_R1

open scoped BigOperators
open Finset
open OMA.R_Erdos1052_erdos_1052_R10_H2_R1 hiding H1 H2 H3 main

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  {n : ℕ | (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) ∧ ¬ 3 ∣ n ∧
    52 ≤ padicValNat 2 n ∧ Even (padicValNat 2 n) ∧ 54 ≤ n.primeFactors.card ∧
    (∀ q ∈ n.primeFactors.erase 2,
      7 ≤ q ^ n.factorization q ∧ q ^ n.factorization q % 6 = 1) ∧
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n ∧
    ∑ q ∈ n.primeFactors.erase 2, padicValNat 2 (1 + q ^ n.factorization q) =
      padicValNat 2 n + 1}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R10_H2_R1.H3 := by
  intro h1 h2
  unfold OMA.R_Erdos1052_erdos_1052_R10_H2_R1.H3
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos1052_erdos_1052_R10_H2_R1_H3_R1
