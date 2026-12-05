import OMAReductions.R_Erdos1052_erdos_1052_R17

-- Reduction Erdos1052.erdos_1052.R17.H2.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: the unitary-divisor product formula, sigma*(n) = prod_(p^e || n) (1 + p^e), so n is unitary perfect
--     iff prod (1 + p^e) = 2n. H2: the target with IsUnitaryPerfect replaced by that arithmetic condition.

namespace OMA.R_Erdos1052_erdos_1052_R17_H2_R1

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R17 hiding H1 H2 main

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    4 ≤ padicValNat 2 n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∃ p_max ∈ n.primeFactors.erase 2,
      3 ≤ p_max ∧
      (∀ r ∈ n.primeFactors, r ≤ p_max) ∧
      (p_max ∣ 1 + 2 ^ n.factorization 2 ∨
        ∃ q ∈ n.primeFactors.erase 2,
          q < p_max ∧ 2 ≤ n.factorization q ∧ 2 * p_max ∣ 1 + q ^ n.factorization q)) →
    (∀ r ∈ n.primeFactors,
      r ≤ 1 + 2 ^ n.factorization 2 ∨
        ∃ q ∈ n.primeFactors.erase 2,
          2 ≤ n.factorization q ∧ 2 * r ≤ 1 + q ^ n.factorization q) →
    ((∀ q ∈ n.primeFactors.erase 2, n.factorization q = 1) →
      n ≤ 2 ^ n.factorization 2 * (1 + 2 ^ n.factorization 2).factorial) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R17.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos1052_erdos_1052_R17.H2
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos1052_erdos_1052_R17_H2_R1
