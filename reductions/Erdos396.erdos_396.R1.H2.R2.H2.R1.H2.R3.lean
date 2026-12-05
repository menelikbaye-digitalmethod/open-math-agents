import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1
import Mathlib

/-!
# Auxiliary Structural Decomposition (`R3`) for `Erdos396.erdos_396.R1.H2.R2.H2.R1.H2`
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3


open Finset
open scoped BigOperators

/-- First unconditional invariant (`H1`). -/
def H1 : Prop :=
  ∀ k n p m : ℕ, p.Prime → k < n → k + 1 < p →
    (∀ i ≤ k, padicValNat p (n - i) ≤ m) →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ m

/-- Second unconditional invariant (`H2`). -/
def H2 : Prop :=
  ∀ p n : ℕ, p.Prime →
    ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
      ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

/-- Target step equipped with `H1` and `H2` (`H3`). -/
def H3 : Prop :=
  (∀ k n p m : ℕ, p.Prime → k < n → k + 1 < p →
    (∀ i ≤ k, padicValNat p (n - i) ≤ m) →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ m) →
  (∀ p n : ℕ, p.Prime →
    ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
      ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) →
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k + 1 ≤ n ∧
  (∀ p : ℕ, p.Prime → p ≤ k + 1 →
  (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p ≤
  ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) ∧
  (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k →
  (n - i).factorization p ≤
  ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) ∧
  (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
  (n - i).factorization p ≤
  ((Finset.Icc 1 (Nat.log p (2 * ((n - i) / p)))).filter
  (fun j => p ^ j ≤ 2 * (((n - i) / p) % p ^ j))).card)

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3
