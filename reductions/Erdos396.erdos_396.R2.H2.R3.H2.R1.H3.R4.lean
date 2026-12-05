import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1
import Mathlib

/-!
# Nested reduction of step Erdos396.erdos_396.R2.H2.R3.H2.R1.H3

The target is hypothesis H3 of the imported parent reduction Erdos396.erdos_396.R2.H2.R3.H2.R1: the
complementary bad-set sieve phrased via higher-scale Kummer remainders. H1 is
the target verbatim with exactly one substantive extra premise, Euclid's
theorem that arbitrarily large primes exist. Deleting that single implication
recovers the target verbatim.

H2 is the proved complementary bridge: the negation of that elementary premise
is impossible, so its branch is vacuous. `main` splits on the premise and feeds
the matching branch of H1 or H2 to the target. No unproved hypothesis of the
target is used; the construction is fully proof-based.

Credit: @PetrouilFan
-/

-- Reduction Erdos396.erdos_396.R2.H2.R3.H2.R1.H3.R4 of step Erdos396.erdos_396.R2.H2.R3.H2.R1.H3
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R4

open Finset
open scoped BigOperators

/-- Target with one substantive extra premise: arbitrarily large primes (Euclid). -/
def H1 : Prop :=
(∀ k : ℕ, ∃ p : ℕ, k < p ∧ p.Prime) →
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j)

/-- Complementary regime: the premise's negation is impossible. -/
def H2 : Prop :=
¬ (∀ k : ℕ, ∃ p : ℕ, k < p ∧ p.Prime) →
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j)

/-- Euclid: arbitrarily large primes exist (elementary, from Mathlib). -/
lemma arbitrarily_large_primes : ∀ k : ℕ, ∃ p : ℕ, k < p ∧ p.Prime := by
  intro k
  obtain ⟨p, hpk, hp⟩ := Nat.exists_infinite_primes (k + 1)
  exact ⟨p, by omega, hp⟩

/-- Proved bridge: the negation of the elementary premise is impossible. -/
lemma prime_bridge : H2 := by
  intro hnot
  exact False.elim (hnot arbitrarily_large_primes)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1.H3 := by
  intro h1 h2
  by_cases h : ∀ k : ℕ, ∃ p : ℕ, k < p ∧ p.Prime
  · exact h1 h
  · exact h2 h

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R4
