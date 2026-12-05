import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1
import Mathlib

/-!
# 4-Hypothesis Structural Decomposition (`R1`) for `Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R1.H3`
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1_H3_R1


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
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
  ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
  ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
  ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
  (∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧
  let d := orderOf (2 : ZMod z) / 2
  0 < d ∧ Even (orderOf (2 : ZMod z)) ∧ d ∣ padicValNat 2 n ∧
  Odd (padicValNat 2 n / d)) →
  let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  1 ≤ padicValNat 2 n → S.card + P.card ≤ padicValNat 2 n + 1 →
  2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
  (∀ q ∈ S, q ^ n.factorization q ∣
  (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p))) →
  padicValNat 2 n ≤ A₁

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1.H3 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1_H3_R1
