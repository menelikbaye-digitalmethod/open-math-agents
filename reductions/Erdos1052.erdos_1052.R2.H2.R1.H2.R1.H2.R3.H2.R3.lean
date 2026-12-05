import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R3
import Mathlib

/-!
# 4-Hypothesis Structural Decomposition (`R3`) for `Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H2.R3.H2`
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R3_H2_R3


open Finset
open scoped BigOperators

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
  ∀ q e : ℕ, q.Prime → q ≠ 2 → 3 ≤ e → Odd e →
  1 + q ∣ 1 + q ^ e →
  (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
  {a : ℕ | (1 + q ^ e).factorization 2 +
  ∑ p ∈ Finset.range (q ^ e + 2), (1 + p).factorization 2 < a ∧
  5 ≤ a ∧ (q % 3 = 2 → Even a) ∧ ¬ q ∣ 1 + 2 ^ a ∧
  (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) ∧
  (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) ∧
  ∃ S : Finset ℕ, 4 ≤ S.card ∧
  S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) ∧
  (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
  (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) ∧
  (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) ∧
  (∃ m ∈ S, (∀ p ∈ S, p ≤ m) ∧ 1 + q ^ e < m ∧ m ∣ 1 + 2 ^ a) ∧
  q ^ e ∣ ∏ p ∈ S, (1 + p) ∧
  (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
  2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p)}.Finite

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R3.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R3_H2_R3
