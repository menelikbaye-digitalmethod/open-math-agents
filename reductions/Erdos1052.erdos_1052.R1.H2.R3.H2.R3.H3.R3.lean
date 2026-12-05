import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3
import Mathlib

/-!
# Auxiliary Structural Decomposition (`R3`) for `Erdos1052.erdos_1052.R1.H2.R3.H2.R3.H3`
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3_H3_R3

open Finset
open scoped BigOperators

/-- First unconditional structural invariant (`H1`). -/
def H1 : Prop :=
  ∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)

/-- Second unconditional structural invariant (`H2`). -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

/-- Target bound equipped with `H1` and `H2` (`H3`). -/
def H3 : Prop :=
  (∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)) →
  (∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1) →
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  1 ≤ padicValNat 2 n →
  (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) →
  (1 + 2 ^ padicValNat 2 n) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
  2 ^ (padicValNat 2 n + 1) * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p →
  1 + 2 ^ padicValNat 2 n ∣ ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p →
  (∀ q : ℕ, q.Prime → q ∣ 1 + 2 ^ padicValNat 2 n → q ∈ n.primeFactors.erase 2) →
  (∀ p ∈ n.primeFactors.erase 2,
  1 + p ^ n.factorization p ∣
  2 ^ (padicValNat 2 n + 1) * ∏ q ∈ (n.primeFactors.erase 2).erase p, q ^ n.factorization q) →
  (n.primeFactors.erase 2).card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3.H3 := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3_H3_R3
