import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3
import Mathlib

/-!
# Euler Product Identity and Unit 2-Adic Valuation Decomposition for `Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H2`
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R1

open Finset
open scoped BigOperators

/-- First unconditional structural invariant (`H1`). -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

/-- Second unconditional structural invariant (`H2`). -/
def H2 : Prop :=
  ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
    (1 + p ^ e).factorization 2 = 1

/-- Target bound equipped with `H1` and `H2`. -/
def H3 : Prop :=
  (∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
  (∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
    (1 + p ^ e).factorization 2 = 1) →
  ∀ q : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    4 ≤ S.card → q.Prime → q ∣ c → (S.filter (fun p => q ∣ p + 1)).card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3.H2 := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R1
