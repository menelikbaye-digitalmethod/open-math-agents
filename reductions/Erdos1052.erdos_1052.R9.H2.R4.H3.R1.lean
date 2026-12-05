import OMAReductions.R_Erdos1052_erdos_1052_R9_H2_R4

-- Reduction Erdos1052.erdos_1052.R9.H2.R4.H3.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: the unitary-divisor product formula, sigma*(n) = prod_(p^e || n) (1 + p^e), so n is unitary perfect
--     iff prod (1 + p^e) = 2n. H2: the target with IsUnitaryPerfect replaced by that arithmetic condition.

namespace OMA.R_Erdos1052_erdos_1052_R9_H2_R4_H3_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R9_H2_R4 hiding H1 H2 H3 main

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  ∃ A₀ : ℕ, ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    ¬ 3 ∣ n →
    padicValNat 2 n % 2 = 0 →
    16 ≤ padicValNat 2 n →
    (∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d) ∧ 1 < d), ((d : ℝ))⁻¹ = 1) →
    ((5 / 4 : ℝ) ≤
      ∏ p ∈ n.primeFactors.filter (fun p => p ^ n.factorization p ≤ 4 * padicValNat 2 n),
        (1 + ((p ^ n.factorization p : ℕ) : ℝ)⁻¹)) →
    (∃ p ∈ n.primeFactors, 7 ≤ p ∧ p % 6 = 1 ∧ n.factorization p = 1 ∧ p ≤ 4 * padicValNat 2 n) →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      7 ≤ p ∧ p % 6 = 1) →
    (∀ q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q),
      5 ≤ q ∧ (q % 3 = 2 → n.factorization q % 2 = 0)) →
    padicValNat 2 n ≤ A₀

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R9_H2_R4.H3 := by
  intro h1 h2
  unfold OMA.R_Erdos1052_erdos_1052_R9_H2_R4.H3
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos1052_erdos_1052_R9_H2_R4_H3_R1
