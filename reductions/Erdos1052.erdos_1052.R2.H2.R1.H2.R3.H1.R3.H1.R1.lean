import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R3
import Mathlib

/-!
# 4-Hypothesis Structural Decomposition (`R1`) for `Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H1.R3.H1`
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R3_H1_R1


open Finset
open scoped BigOperators

/-- First unconditional invariant (`H1`). -/
def H1 : Prop :=
  ∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)

/-- Second unconditional invariant (`H2`). -/
def H2 : Prop :=
  ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
    (1 + p ^ e).factorization 2 = 1

/-- Third unconditional invariant (`H3`). -/
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

/-- Target step equipped with `H1`, `H2`, and `H3` (`H4`). -/
def H4 : Prop :=
  (∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)) →
  (∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
    (1 + p ^ e).factorization 2 = 1) →
  (∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
  ∀ q k₀ j : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → 2 ≤ k₀ → 1 ≤ j → 2 ^ (k₀ - 1) < q ^ j →
  {a : ℕ | k₀ ≤ a ∧ Odd a ∧ ¬ 3 ∣ a ∧ ¬ q ∣ 2 ^ a + 1 ∧ Squarefree (2 ^ a + 1) ∧
  ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧ 3 ∈ S' ∧
  (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
  (∃ p ∈ S', q ∣ 1 + p) ∧
  (∃ M ∈ S', (∀ p ∈ S', p ≤ M) ∧ M ∣ 2 ^ a + 1) ∧
  2 ^ a + 1 ∣ ∏ p ∈ S', p ∧ q ^ j ∣ ∏ p ∈ S', (1 + p) ∧
  (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p}.Finite

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R3.H1 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R3_H1_R1
