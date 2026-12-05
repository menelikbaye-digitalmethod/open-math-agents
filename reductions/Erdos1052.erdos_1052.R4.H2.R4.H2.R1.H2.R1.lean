import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R4_H2_R1

-- Reduction Erdos1052.erdos_1052.R4.H2.R4.H2.R1.H2.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: the unitary-divisor product formula, sigma*(n) = prod_(p^e || n) (1 + p^e), so n is unitary perfect
--     iff prod (1 + p^e) = 2n. H2: the target with IsUnitaryPerfect replaced by that arithmetic condition.

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R4_H2_R1_H2_R1

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R4_H2_R4_H2_R1 hiding H1 H2 H3 main

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  ∃ K₂ : ℕ, ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    let S₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R_even := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))
    let R_odd1 := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q) ∧ q % 4 = 1)
    let R_odd3 := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q) ∧ q % 4 = 3)
    1 ≤ n.factorization 2 → S₁.Nonempty →
    (∀ q ∈ R_odd1, 3 ≤ n.factorization q ∧ (1 + q ^ n.factorization q).factorization 2 = 1 ∧
      ∃ w : ℕ, (1 + q) * w = 1 + q ^ n.factorization q ∧ w % 2 = 1 ∧ 7 ≤ w) →
    S₁.card + R_even.card + R_odd1.card + 2 * R_odd3.card ≤ n.factorization 2 + 1 →
    R_odd1.card ≤ K₂

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R4_H2_R1.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos1052_erdos_1052_R4_H2_R4_H2_R1.H2
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos1052_erdos_1052_R4_H2_R4_H2_R1_H2_R1
