import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2

def H1 : Prop :=
  ∃ G₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := n.factorization 2
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    5 ≤ a → Odd a →
    (¬ ∃ r e : ℕ, r.Prime ∧ r ≠ 3 ∧ a = r ^ e) →
    ¬ 3 ∣ n →
    Nat.gcd a (2 ^ a + 1) ≤ G₁

def H2 : Prop :=
  ∃ G₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := n.factorization 2
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    5 ≤ a → Odd a →
    (¬ ∃ r e : ℕ, r.Prime ∧ r ≠ 3 ∧ a = r ^ e) →
    a % 6 = 3 ∧ ¬ 9 ∣ n →
    Nat.gcd a (2 ^ a + 1) ≤ G₁

def H3 : Prop :=
  ∃ G₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := n.factorization 2
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    5 ≤ a → Odd a →
    (¬ ∃ r e : ℕ, r.Prime ∧ r ≠ 3 ∧ a = r ^ e) →
    a + 1 < (n.primeFactors.erase 2).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ p % 4 = 3 ∧ Odd (n.factorization p))).card →
    Nat.gcd a (2 ^ a + 1) ≤ G₁

def H4 : Prop :=
  ∃ G₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := n.factorization 2
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    5 ≤ a → Odd a →
    (¬ ∃ r e : ℕ, r.Prime ∧ r ≠ 3 ∧ a = r ^ e) →
    3 ∣ n →
    (a % 6 = 3 → 9 ∣ n) →
    (n.primeFactors.erase 2).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ p % 4 = 3 ∧ Odd (n.factorization p))).card ≤ a + 1 →
    Nat.gcd a (2 ^ a + 1) ≤ G₁

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨G1, h1⟩ ⟨G2, h2⟩ ⟨G3, h3⟩ ⟨G4, h4⟩
  refine ⟨max (max G1 G2) (max G3 G4), fun n hn hS4 ha5 haOdd hnoPow => ?_⟩
  by_cases h3n : 3 ∣ n
  · by_cases h9n : n.factorization 2 % 6 = 3 ∧ ¬ 9 ∣ n
    · exact (h2 n hn hS4 ha5 haOdd hnoPow h9n).trans (le_trans (le_max_right _ _) (le_max_left _ _))
    · by_cases h2ad : n.factorization 2 + 1 <
          (n.primeFactors.erase 2).card +
          (n.primeFactors.filter (fun p => p ≠ 2 ∧ p % 4 = 3 ∧ Odd (n.factorization p))).card
      · exact (h3 n hn hS4 ha5 haOdd hnoPow h2ad).trans (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact (h4 n hn hS4 ha5 haOdd hnoPow h3n
            (fun hmod => not_not.mp fun hn9 => h9n ⟨hmod, hn9⟩)
            (Nat.not_lt.mp h2ad)).trans (le_trans (le_max_right _ _) (le_max_right _ _))
  · exact (h1 n hn hS4 ha5 haOdd hnoPow h3n).trans (le_trans (le_max_left _ _) (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2
