import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2
import Mathlib

/-!
# Auxiliary Structural Decomposition (`R1`) for `Erdos1052.erdos_1052.R3.H2.R2.H2`
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1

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

/-- Open core equipped with `H1` and `H2` (`H3`). -/
def H3 : Prop :=
  (∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
  (∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
    (1 + p ^ e).factorization 2 = 1) →
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R2.H2 := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1
