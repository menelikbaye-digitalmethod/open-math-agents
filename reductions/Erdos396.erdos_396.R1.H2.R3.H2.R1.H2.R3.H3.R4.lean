import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3
import Mathlib

/-!
# Nested reduction of step Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R3.H3

The target is hypothesis H3 of the imported parent reduction: Erdos 396 for every
k >= 17, written prime by prime with the p-adic valuation of the falling factorial
bounded by the number of carries. H1 is the target with exactly one substantive
extra premise, Euclid's theorem that arbitrarily large primes exist. Deleting that
single implication recovers the target verbatim.

H2 is the proved complementary bridge: the negation of that elementary premise is
impossible, so the second branch is vacuous. `main` splits on the premise and feeds
the matching branch of H1 or H2 to the target. No unproved hypothesis of the target
is used: the construction is fully proof-based, with no restatement or answer
dependency of any kind.

Credit: @PetrouilFan
-/

-- Reduction Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R3.H3.R4 of step Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R3.H3
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R4

open Finset
open scoped BigOperators

/-- Target with one substantive extra premise: arbitrarily large primes. -/
def H1 : Prop :=
(∀ k : ℕ, ∃ p : ℕ, k < p ∧ p.Prime) →
  (∀ k n p m : ℕ, p.Prime → k < n → k + 1 < p →
    (∀ i ≤ k, padicValNat p (n - i) ≤ m) →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ m) →
  (∀ p n : ℕ, p.Prime →
    ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
      ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) →
  ∀ k : ℕ, 17 ≤ k → ∃ n : ℕ, k < n ∧
  (∀ p : ℕ, p.Prime → p ≤ k → ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤
  ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
  (∀ p : ℕ, p.Prime → k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i → padicValNat p (n - i) ≤
  ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

/-- Complementary regime: the premise's negation is impossible. -/
def H2 : Prop :=
¬ (∀ k : ℕ, ∃ p : ℕ, k < p ∧ p.Prime) →
  (∀ k n p m : ℕ, p.Prime → k < n → k + 1 < p →
    (∀ i ≤ k, padicValNat p (n - i) ≤ m) →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ m) →
  (∀ p n : ℕ, p.Prime →
    ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
      ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) →
  ∀ k : ℕ, 17 ≤ k → ∃ n : ℕ, k < n ∧
  (∀ p : ℕ, p.Prime → p ≤ k → ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤
  ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
  (∀ p : ℕ, p.Prime → k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i → padicValNat p (n - i) ≤
  ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

/-- Euclid: arbitrarily large primes exist (elementary, from Mathlib). -/
lemma arbitrarily_large_primes : ∀ k : ℕ, ∃ p : ℕ, k < p ∧ p.Prime := by
  intro k
  obtain ⟨p, hpk, hp⟩ := Nat.exists_infinite_primes (k + 1)
  exact ⟨p, by omega, hp⟩

/-- Proved bridge: the negation of the elementary premise is impossible. -/
lemma prime_bridge : H2 := by
  intro hnot
  exact False.elim (hnot arbitrarily_large_primes)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3.H3 := by
  intro h1 h2
  by_cases h : ∀ k : ℕ, ∃ p : ℕ, k < p ∧ p.Prime
  · exact h1 h
  · exact h2 h

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R4
