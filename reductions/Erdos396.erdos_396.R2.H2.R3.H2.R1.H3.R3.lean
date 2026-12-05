import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1
import Mathlib

/-!
# Auxiliary Structural Decomposition (`R3`) for `Erdos396.erdos_396.R2.H2.R3.H2.R1.H3`
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R3

open Finset
open scoped BigOperators

/-- First unconditional divisibility invariant (`H1`). -/
def H1 : Prop :=
  ∀ n p j : ℕ, p.Prime → 1 ≤ j → 2 * (n / p ^ j) < (2 * n) / p ^ j → p ∣ n.centralBinom

/-- Second unconditional divisibility invariant (`H2`). -/
def H2 : Prop :=
  ∀ m p : ℕ, 9 ≤ m → p.Prime → m < p → (m.descFactorial 9).factorization p = 0

/-- Target step equipped with `H1` and `H2` (`H3`). -/
def H3 : Prop :=
  (∀ n p j : ℕ, p.Prime → 1 ≤ j → 2 * (n / p ^ j) < (2 * n) / p ^ j → p ∣ n.centralBinom) →
  (∀ m p : ℕ, 9 ≤ m → p.Prime → m < p → (m.descFactorial 9).factorization p = 0) →
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
  (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
  ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ range T ∧
  E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
  ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
  p ∣ M * (t + 1) - 1 - i →
  ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j)

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1.H3 := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R3
