import OMAReductions.R_Erdos1052_erdos_1052_R8_H2_R4

-- Reduction Erdos1052.erdos_1052.R8.H2.R4.H2.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: the unitary-divisor product formula, sigma*(n) = prod_(p^e || n) (1 + p^e), so n is unitary perfect
--     iff prod (1 + p^e) = 2n. H2: the target with IsUnitaryPerfect replaced by that arithmetic condition.

namespace OMA.R_Erdos1052_erdos_1052_R8_H2_R4_H2_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R8_H2_R4 hiding H1 H2 main

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  {n : ℕ | (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) ∧ 7 ≤ padicValNat 2 n ∧
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n ∧
    (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) =
      padicValNat 2 n + 1 ∧
    (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) =
      ((2 : ℚ) ^ (padicValNat 2 n + 1)) / ((2 : ℚ) ^ padicValNat 2 n + 1)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R8_H2_R4.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos1052_erdos_1052_R8_H2_R4.H2
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos1052_erdos_1052_R8_H2_R4_H2_R1
