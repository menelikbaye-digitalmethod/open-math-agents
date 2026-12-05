import OMAReductions.R_Erdos1052_erdos_1052_R8_H2_R3

-- Reduction Erdos1052.erdos_1052.R8.H2.R3.H3.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: the unitary-divisor product formula, sigma*(n) = prod_(p^e || n) (1 + p^e), so n is unitary perfect
--     iff prod (1 + p^e) = 2n. H2: the target with IsUnitaryPerfect replaced by that arithmetic condition.

namespace OMA.R_Erdos1052_erdos_1052_R8_H2_R3_H3_R1

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R8_H2_R3 hiding H1 H2 H3 main

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) → A₂ < padicValNat 2 n → 4 ≤ padicValNat 2 n → 4 ≤ (n.primeFactors.erase 2).card → (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 → ¬ Squarefree (n / 2 ^ padicValNat 2 n) → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n → (∃ r ∈ n.primeFactors.erase 2, 2 ≤ n.factorization r) → (∑ p ∈ (n.primeFactors.erase 2).filter (fun p => 2 ≤ n.factorization p), (1 + p ^ n.factorization p).factorization 2) + (∑ p ∈ (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1), (1 + p).factorization 2) = padicValNat 2 n + 1 → ∀ q ∈ n.primeFactors.erase 2, q ∣ 2 ^ padicValNat 2 n + 1 → q % (2 * padicValNat 2 n) = 1 → q ≤ 2 * padicValNat 2 n

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R8_H2_R3.H3 := by
  intro h1 h2
  unfold OMA.R_Erdos1052_erdos_1052_R8_H2_R3.H3
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos1052_erdos_1052_R8_H2_R3_H3_R1
