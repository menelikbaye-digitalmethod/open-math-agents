import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R3

-- Reduction Erdos1052.erdos_1052.R6.H3.R2.H3.R3.H2.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: the unitary-divisor product formula, sigma*(n) = prod_(p^e || n) (1 + p^e), so n is unitary perfect
--     iff prod (1 + p^e) = 2n. H2: the target with IsUnitaryPerfect replaced by that arithmetic condition.

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R3_H2_R1


open OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R3 hiding H1 H2 main

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) → 4 ∣ padicValNat 2 n →
    50 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) →
    ¬ 5 ∣ n →
    (∃ q : ℕ, q.Prime ∧ 17 ≤ q ∧ q % 12 = 5 ∧ q ∣ 2 ^ padicValNat 2 n + 1 ∧
      q ^ 2 ∣ n ∧ Even (n.factorization q)) →
    (let S := (n.primeFactors.erase 2).filter (fun p => 2 ≤ n.factorization p)
      let E := ∏ p ∈ S, (p:ℚ) / ((p:ℚ)-1)
      11/9 < E ∧ (7 ∈ S → 27/20 < E) ∧ 3 ≤ S.card) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R3.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R3.H2
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R3_H2_R1
