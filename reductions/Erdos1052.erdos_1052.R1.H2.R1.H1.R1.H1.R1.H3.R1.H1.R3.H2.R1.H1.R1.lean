import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R3.H2.R1.H1.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: the unitary-divisor product formula, sigma*(n) = prod_(p^e || n) (1 + p^e), so n is unitary perfect
--     iff prod (1 + p^e) = 2n. H2: the target with IsUnitaryPerfect replaced by that arithmetic condition.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_three_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H2_R1 hiding H1 H2 main

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → 500 < n.factorization 3 →
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3} : Finset ℕ))
    ∀ T : Finset ℕ, T ⊆ P →
    (∀ p ∈ T, ∀ q ∈ P, q ∣ p + 1 → q ∈ T) → (∀ q ∈ T, ∀ p ∈ P, q ∣ p + 1 → p ∈ T) →
    (∀ c ∈ P, c ∣ 3 ^ n.factorization 3 + 1 → c ∈ T) →
    (∃ x y : ℕ, x ≤ n.factorization 2 + 1 ∧ y ≤ n.factorization 3 ∧
      (3 ^ n.factorization 3 + 1) * ∏ p ∈ T, (p + 1) = 2 ^ x * 3 ^ y * ∏ p ∈ T, p) →
    ∃ rank : ℕ → ℕ, (∀ p ∈ T, rank p ≤ D) ∧ ∀ p ∈ T, ∀ q ∈ T, q ∣ p + 1 → rank q < rank p

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H2_R1.H1 := by
  intro h1 h2
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H2_R1.H1
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H2_R1_H1_R1
