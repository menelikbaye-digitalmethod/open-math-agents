import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1
import Mathlib

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R1

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ 2 ∣ n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
    (1 + p ^ e).factorization 2 = 1

def H3 : Prop :=
  (∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ 2 ∣ n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
  (∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
    (1 + p ^ e).factorization 2 = 1) →
  (∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors, ∀ r ∈ n.primeFactors,
      q ≠ r → p ∣ 1 + q ^ n.factorization q → p ∣ 1 + r ^ n.factorization r → p ≤ B)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1.H2 := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R1
