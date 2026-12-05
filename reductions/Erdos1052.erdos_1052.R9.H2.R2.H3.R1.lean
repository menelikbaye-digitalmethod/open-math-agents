import OMAReductions.R_Erdos1052_erdos_1052_R9_H2_R2

-- Reduction Erdos1052.erdos_1052.R9.H2.R2.H3.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: the unitary-divisor product formula, sigma*(n) = prod_(p^e || n) (1 + p^e), so n is unitary perfect
--     iff prod (1 + p^e) = 2n. H2: the target with IsUnitaryPerfect replaced by that arithmetic condition.

namespace OMA.R_Erdos1052_erdos_1052_R9_H2_R2_H3_R1


open OMA.R_Erdos1052_erdos_1052_R9_H2_R2 hiding H1 H2 H3 H4 main

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) → 5 ≤ padicValNat 2 n → 5 ≤ n.primeFactors.card ∧ 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n ∧ (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R9_H2_R2.H3 := by
  intro h1 h2
  unfold OMA.R_Erdos1052_erdos_1052_R9_H2_R2.H3
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos1052_erdos_1052_R9_H2_R2_H3_R1
