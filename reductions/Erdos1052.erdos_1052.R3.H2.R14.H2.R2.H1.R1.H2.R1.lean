import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R2_H1_R1

-- Reduction Erdos1052.erdos_1052.R3.H2.R14.H2.R2.H1.R1.H2.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: the unitary-divisor product formula, sigma*(n) = prod_(p^e || n) (1 + p^e), so n is unitary perfect
--     iff prod (1 + p^e) = 2n. H2: the target with IsUnitaryPerfect replaced by that arithmetic condition.

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R2_H1_R1_H2_R1


open OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R2_H1_R1 hiding H1 H2 main

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  ∃ B : ℕ, ∀ n P : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) → P ∈ n.primeFactors →
    (∀ q ∈ n.primeFactors, q ≤ P) → P ∣ 2 ^ padicValNat 2 n + 1 →
    ∀ d : ℕ, ((2 ^ padicValNat 2 n + 1).primeFactors.filter
      (fun p => orderOf (2 : ZMod p) = d)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R2_H1_R1.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R2_H1_R1.H2
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R2_H1_R1_H2_R1
