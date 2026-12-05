import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R3

open Finset

def H1 : Prop :=
  ∀ n p j : ℕ, 0 < p → 2 * (n / p ^ j) ≤ (2 * n) / p ^ j

def H2 : Prop :=
  ∀ n p : ℕ, p.Prime → 0 < n → ∀ j : ℕ, Nat.log p (2 * n) < j → (2 * n) / p ^ j = 0

def H3 : Prop :=
  ∀ n p j : ℕ, p.Prime → 1 ≤ n → p ^ j ≤ 2 * (n % p ^ j) → j ≤ Nat.log p (2 * n)

def H4 : Prop :=
  (∀ n p j : ℕ, 0 < p → 2 * (n / p ^ j) ≤ (2 * n) / p ^ j) →
  (∀ n p : ℕ, p.Prime → 0 < n → ∀ j : ℕ, Nat.log p (2 * n) < j → (2 * n) / p ^ j = 0) →
  (∀ n p j : ℕ, p.Prime → 1 ≤ n → p ^ j ≤ 2 * (n % p ^ j) → j ≤ Nat.log p (2 * n)) →
  (∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ n : ℕ, k < n ∧
 (∀ p : ℕ, p.Prime → p ≤ k + 1 →
 ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
 ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
 (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ n → ∀ i ≤ k,
 padicValNat p (n - i) ≤
 ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1.H2
  convert h4 h1 h2 h3

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R3
