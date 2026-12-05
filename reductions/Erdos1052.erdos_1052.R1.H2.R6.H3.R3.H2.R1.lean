import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R6.H3.R3.H2.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: the unitary-divisor product formula, sigma*(n) = prod_(p^e || n) (1 + p^e), so n is unitary perfect
--     iff prod (1 + p^e) = 2n. H2: the target with IsUnitaryPerfect replaced by that arithmetic condition.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R3_H2_R1


open OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R3 hiding H1 H2 main

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  ∃ K : ℕ, ∀ n q b p r : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    q.Prime → q ≠ 2 → 3 < b → padicValNat 2 n = q * b →
    q ∣ 2 ^ b + 1 → p ∈ n.primeFactors → r ∈ n.primeFactors →
    orderOf (2 : ZMod p) = 2 * b → orderOf (2 : ZMod r) = 2 * (q * b) →
    n.primeFactors.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R3.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R3.H2
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R3_H2_R1
