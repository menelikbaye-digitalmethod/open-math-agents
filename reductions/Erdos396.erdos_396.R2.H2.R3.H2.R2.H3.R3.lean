import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R2
import Mathlib

/-!
# Auxiliary Structural Decomposition (`R3`) for `Erdos396.erdos_396.R2.H2.R3.H2.R2.H3`
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R3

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
  (∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
  L ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  (∀ p n : ℕ, p.Prime →
  ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
  ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
  (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
  ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
  (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
  ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
  p ∣ M * (t + 1) - 1 - i →
  p ^ 2 ≤ 2 * (M * (t + 1) - 1) ∧
  ∃ j : ℕ, 2 ≤ j ∧
  2 * ((M * (t + 1) - 1) / p ^ j) < (2 * (M * (t + 1) - 1)) / p ^ j

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R2.H3 := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R3
