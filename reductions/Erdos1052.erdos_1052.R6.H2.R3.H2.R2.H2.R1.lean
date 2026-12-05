import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R2

-- Reduction Erdos1052.erdos_1052.R6.H2.R3.H2.R2.H2.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: the unitary-divisor product formula, sigma*(n) = prod_(p^e || n) (1 + p^e), so n is unitary perfect
--     iff prod (1 + p^e) = 2n. H2: the target with IsUnitaryPerfect replaced by that arithmetic condition.

namespace OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R2_H2_R1

open scoped BigOperators Classical
open Finset
open OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R2 hiding H1 H2 H3 main

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    n.factorization 3 = 1 → 5 ≤ n.primeFactors.card → 4 ≤ padicValNat 2 n →
    (2 ^ padicValNat 2 n + 1) ∣ n / 2 ^ padicValNat 2 n →
    (n.primeFactors.erase 2).card +
      (n.primeFactors.filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      padicValNat 2 n + 1 →
    ((Odd (padicValNat 2 n) ∧ ¬ 3 ∣ padicValNat 2 n ∧
        ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ^ n.factorization p % 3 = 1) ∨
     (Even (padicValNat 2 n) ∧
        ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 3 ∧ q % 3 = 2 ∧ Odd (n.factorization q) ∧
          (1 + q ^ n.factorization q).factorization 3 = 1 ∧
          ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ q → p ^ n.factorization p % 3 = 1)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R2.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R2.H2
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R2_H2_R1
