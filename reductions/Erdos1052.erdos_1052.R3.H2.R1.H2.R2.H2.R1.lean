import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2
import Mathlib

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1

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
  (∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ A)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2.H2 := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1
