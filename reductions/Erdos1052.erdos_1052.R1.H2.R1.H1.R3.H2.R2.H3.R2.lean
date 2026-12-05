import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2
import Mathlib

/-!
# 4-Hypothesis Structural Decomposition (`R2`) for `Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H2.R2.H3`
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2_H3_R2


open Finset
open scoped BigOperators

/-- First unconditional invariant (`H1`). -/
def H1 : Prop :=
  ∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)

/-- Second unconditional invariant (`H2`). -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

/-- Third unconditional invariant (`H3`). -/
def H3 : Prop :=
  ∀ (P : Finset ℕ) (e : ℕ → ℕ),
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3

/-- Target step equipped with `H1`, `H2`, and `H3` (`H4`). -/
def H4 : Prop :=
  (∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)) →
  (∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
  (∀ (P : Finset ℕ) (e : ℕ → ℕ),
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3) →
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
  ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
  ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
  ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
  (∀ z ∈ S, ¬ z ∣ 2 ^ padicValNat 2 n + 1) →
  Squarefree (2 ^ padicValNat 2 n + 1) →
  (∀ p : ℕ, p.Prime → p ∣ 2 ^ padicValNat 2 n + 1 → n.factorization p = 1) →
  (∏ z ∈ S, z ^ n.factorization z) ∣
  (∏ z ∈ S, (1 + z ^ n.factorization z)) *
  (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) →
  1 ≤ padicValNat 2 n →
  padicValNat 2 n + 1 =
  ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
  S.Nonempty →
  (2 ^ padicValNat 2 n + 1).primeFactors ⊆
  n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) →
  (2 ^ padicValNat 2 n + 1).primeFactors.card + S.card ≤ padicValNat 2 n + 1 →
  padicValNat 2 n ≤ A₂

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2.H3 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2_H3_R2
