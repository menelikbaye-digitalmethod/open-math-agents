import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3
import Mathlib

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3_H3_R3

open Finset
open scoped BigOperators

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
  ((∀ k n p m : ℕ, p.Prime → k < n → k + 1 < p →
 (∀ i ≤ k, padicValNat p (n - i) ≤ m) →
 ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ m) →
 (∀ p n : ℕ, p.Prime →
 ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
 ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) →
 ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k < n ∧
 (∀ p : ℕ, p.Prime → p ≤ k → ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤
 ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
 (∀ p : ℕ, p.Prime → k < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k → p ∣ n - i →
 padicValNat p (n - i) ≤
 ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
 (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
 padicValNat p (n - i) ≤
 ((Finset.Ico 1 (2 * ((n - i) / p ^ padicValNat p (n - i)) + 1)).filter
 fun j => p ^ j ≤ 2 * (((n - i) / p ^ padicValNat p (n - i)) % p ^ j)).card))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3.H3 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3.H3
  convert h4 h1 h2 h3

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3_H3_R3
