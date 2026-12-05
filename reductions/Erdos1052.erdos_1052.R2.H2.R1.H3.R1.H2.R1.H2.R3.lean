import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R1
import Mathlib

/-!
# 4-Hypothesis Structural Decomposition (`R3`) for `Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H2.R1.H2`
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R1_H2_R3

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
  ∀ d k : ℕ, Odd d → 1 < d → ¬ 3 ∣ d → d < 2 ^ k → 2 ^ k < 2 * d →
  2 ≤ d.primeFactors.card →
  (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
  2 ^ k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q + 1))) →
  {a : ℕ | max 5 k ≤ a ∧ a % 6 ≠ 3 ∧
  (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ d → ¬ r ^ 2 ∣ 2 ^ a + 1) ∧
  (∀ q ∈ d.primeFactors, ¬ q ^ (d.factorization q + 1) ∣ 2 ^ a + 1) ∧
  ∃ T : Finset ℕ,
  (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) ∧
  (Odd a → 3 ∈ T ∧ ∀ p ∈ T, ¬ 3 ∣ 1 + p) ∧
  ((∀ q ∈ d.primeFactors, q % 3 = 1) → 3 ∈ T) ∧
  (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ d → r ∣ 2 ^ a + 1 → r ∈ T) ∧
  (∀ p ∈ T, ∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ d → r ∣ 1 + p →
  r ∈ T ∧ ¬ r ^ 2 ∣ 1 + p ∧ ¬ r ∣ 2 ^ a + 1 ∧ ∀ p' ∈ T, r ∣ 1 + p' → p = p') ∧
  (∀ q ∈ d.primeFactors,
  (T.filter (fun p => q ∣ 1 + p)).card + (2 ^ a + 1).factorization q ≤ d.factorization q) ∧
  (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p)}.Finite

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R1_H2_R3
