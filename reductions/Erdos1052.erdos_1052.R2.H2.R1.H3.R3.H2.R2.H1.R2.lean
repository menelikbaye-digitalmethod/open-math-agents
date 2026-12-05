import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2
import Mathlib

/-!
# 4-Hypothesis Structural Decomposition (`R2`) for `Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H2.R2.H1`
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H1_R2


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
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
  2 ≤ c.primeFactors.card →
  (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) < 2 * c →
  ∃ V : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
  let b := 2 ^ a * c
  let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
  5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
  (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
  u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
  ∀ p ∈ S, 3 ≤ (1 + p).factorization 2 → p % 24 = 7 →
  ¬ p ∣ 2 ^ a + 1 →
  ¬ p ∣ (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) →
  (∃ r ∈ S, p ∣ 1 + r ∧ 2 * p - 1 ≤ r) →
  (1 + p).factorization 2 ≤ V

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2.H1 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H1_R2
