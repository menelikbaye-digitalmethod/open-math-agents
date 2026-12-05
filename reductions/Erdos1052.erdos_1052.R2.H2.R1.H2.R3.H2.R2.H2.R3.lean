import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R2
import Mathlib

/-!
# 4-Hypothesis Structural Decomposition (`R3`) for `Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R2.H2`
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R2_H2_R3

open scoped BigOperators
open Finset

/-- First unconditional invariant (`H1`). -/
def H1 : Prop :=
  ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
    (1 + p ^ e).factorization 2 = 1

/-- Second unconditional invariant (`H2`). -/
def H2 : Prop :=
  ∀ (P : Finset ℕ) (e : ℕ → ℕ),
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3

/-- Third unconditional invariant (`H3`). -/
def H3 : Prop :=
  ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

/-- Target step equipped with `H1`, `H2`, and `H3` (`H4`). -/
def H4 : Prop :=
  (∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
    (1 + p ^ e).factorization 2 = 1) →
  (∀ (P : Finset ℕ) (e : ℕ → ℕ),
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3) →
  (∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1) →
  ∀ q k₀ j : ℕ, q.Prime → q ≠ 2 → 2 ≤ k₀ → 1 ≤ j → 2 ^ (k₀ - 1) < q ^ j →
  {a : ℕ | k₀ ≤ a ∧ Odd a ∧ 3 ∣ 2 ^ a + 1 ∧ q ∣ 2 ^ a + 1 ∧
  (2 ^ a + 1).factorization q ≤ j ∧ Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
  ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
  (q = 3 ∨ (3 ∈ S' ∧ k₀ + 1 ≤ a ∧ S'.card ≤ a - k₀)) ∧
  (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
  ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
  (∏ p ∈ S', (1 + p)).factorization 2 = a + 1 - k₀ ∧
  (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p}.Finite

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R2.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R2_H2_R3
