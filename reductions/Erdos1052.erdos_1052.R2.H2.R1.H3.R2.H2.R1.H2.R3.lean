import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R1
import Mathlib

/-!
# 4-Hypothesis Structural Decomposition (`R3`) for `Erdos1052.erdos_1052.R2.H2.R1.H3.R2.H2.R1.H2`
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R1_H2_R3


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
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
  2 ≤ c.primeFactors.card →
  (¬ (¬7 ∣ c ∧ ¬13 ∣ c ∧
  91 ∣ ∏ p ∈ c.primeFactors, (1+p^c.factorization p))) →
  ∃ E : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
  let b := 2^a*c
  let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
  5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
  (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
  u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
  let d := fun x : ℕ => ordCompl[2] (1+x)
  ∀ p k : ℕ, (∀ i ≤ k, d^[i] p ∈ S) →
  (∑ i ∈ Finset.range k, if 1 + d^[i] p = 2 * d (d^[i] p) then 0 else 1) ≤ E

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R1.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R1_H2_R3
