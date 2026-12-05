import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H4.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H4.R1.H2
-- Credit: @athenasgarden
-- Splits the step by the residue of a = padicValNat 2 n modulo 6. The step's own
-- source premise is exactly this dichotomy: when a % 6 = 3 it supplies
-- 9 ∣ 2 ^ a + 1, and when a % 6 ≠ 3 it instead supplies a prime divisor q of n
-- with q % 3 = 2 and odd exponent. The two hypotheses are the uniform bound on a
-- in those two classes, which carry genuinely different forcing data.
-- Proving both hypotheses proves the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R2

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card → 3 ∈ S →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (5 ∈ S → ∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    ((padicValNat 2 n % 6 = 3 ∧ 9 ∣ 2 ^ padicValNat 2 n + 1) ∨
      (padicValNat 2 n % 6 ≠ 3 ∧ ¬ 9 ∣ 2 ^ padicValNat 2 n + 1 ∧
        ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 3 ∧ q % 3 = 2 ∧ n.factorization q % 2 = 1)) →
    (∃ u p : ℕ, Odd u ∧ n.factorization 3 = 128 * u ∧ n.factorization 3 % 256 = 128 ∧
      p.Prime ∧ p ∣ n ∧ p % 3 = 2 ∧ p % 1536 = 257 ∧ 257 ≤ p ∧ 257 ∣ n ∧
      p ∣ (3 ^ 128 + 1) / 2 ∧ orderOf (3 : ZMod p) = 256 ∧
      256 ∣ p - 1 ∧ ¬ 512 ∣ p - 1) →
    padicValNat 2 n % 6 = 3 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card → 3 ∈ S →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (5 ∈ S → ∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    ((padicValNat 2 n % 6 = 3 ∧ 9 ∣ 2 ^ padicValNat 2 n + 1) ∨
      (padicValNat 2 n % 6 ≠ 3 ∧ ¬ 9 ∣ 2 ^ padicValNat 2 n + 1 ∧
        ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 3 ∧ q % 3 = 2 ∧ n.factorization q % 2 = 1)) →
    (∃ u p : ℕ, Odd u ∧ n.factorization 3 = 128 * u ∧ n.factorization 3 % 256 = 128 ∧
      p.Prime ∧ p ∣ n ∧ p % 3 = 2 ∧ p % 1536 = 257 ∧ 257 ≤ p ∧ 257 ∣ n ∧
      p ∣ (3 ^ 128 + 1) / 2 ∧ orderOf (3 : ZMod p) = 256 ∧
      256 ∣ p - 1 ∧ ¬ 512 ∣ p - 1) →
    padicValNat 2 n % 6 ≠ 3 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n hn S hS hcard h3S hforb h5S h7S hwit hsrc hwit128 => ?_⟩
  by_cases h6 : padicValNat 2 n % 6 = 3
  · exact (h1 n hn S hS hcard h3S hforb h5S h7S hwit hsrc hwit128 h6).trans (le_max_left _ _)
  · exact (h2 n hn S hS hcard h3S hforb h5S h7S hwit hsrc hwit128 h6).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R2
