import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2
import Mathlib

/-!
# Auxiliary Structural Decomposition (`R3`) for `Erdos396.erdos_396.R1.H2.R1.H2.R2.H2`
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R3

open Finset
open scoped Classical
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
  by
  classical
  exact ∃ C : ℕ, ∀ L : ℕ, ∃ N ≥ L,
  N < C * ((Finset.range N).filter (fun m => 9 ≤ m ∧
  ∀ p : ℕ, p.Prime → 17 < p →
  (m.descFactorial 9).factorization p ≤ m.centralBinom.factorization p ∧
  ((m + 9).descFactorial 9).factorization p ≤
  (m + 9).centralBinom.factorization p)).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R3
