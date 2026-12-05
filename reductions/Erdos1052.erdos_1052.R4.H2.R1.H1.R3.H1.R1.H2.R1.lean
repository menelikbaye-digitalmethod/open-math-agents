import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R3_H1_R1

-- Reduction Erdos1052.erdos_1052.R4.H2.R1.H1.R3.H1.R1.H2.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: the unitary-divisor product formula, sigma*(n) = prod_(p^e || n) (1 + p^e), so n is unitary perfect
--     iff prod (1 + p^e) = 2n. H2: the target with IsUnitaryPerfect replaced by that arithmetic condition.

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R3_H1_R1_H2_R1


open OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R3_H1_R1 hiding H1 H2 H3 main

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    let S := n.primeFactors.filter (fun q => q ≠ 2 ∧ Even (n.factorization q))
    let U := n.primeFactors.filter (fun p => p ≠ 2 ∧ Odd (n.factorization p))
    (S.filter (fun q => ∃ p ∈ U, q ∣ 1 + p)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R3_H1_R1.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R3_H1_R1.H2
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R3_H1_R1_H2_R1
