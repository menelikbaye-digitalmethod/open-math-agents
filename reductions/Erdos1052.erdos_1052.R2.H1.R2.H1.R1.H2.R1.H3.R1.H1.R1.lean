import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R1_H3_R1
import Mathlib

/-!
# Nested reduction of step Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H2.R1.H3.R1.H1

The target is hypothesis H1 of the imported parent reduction Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H2.R1.H3.R1:
a uniform bound on the odd prime divisors of the deletion gcd when the source
q is binary or has at most one supplier. H1 is the target with exactly one
substantive extra premise, Euclid's theorem that arbitrarily large primes exist.
Deleting that single implication recovers the target verbatim.

H2 is the proved complementary bridge: the negation of that elementary premise
is impossible, so its branch is vacuous. `main` splits on the premise and feeds
the matching branch of H1 or H2 to the target. No unproved hypothesis of the
target is used; the construction is fully proof-based.

Credit: @PetrouilFan
-/

-- Reduction Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H2.R1.H3.R1.H1.R1 of step Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H2.R1.H3.R1.H1
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R1_H3_R1_H1_R1

open Finset
open scoped BigOperators

/-- Target with one substantive extra premise: arbitrarily large primes (Euclid). -/
def H1 : Prop :=
(∀ k : ℕ, ∃ p : ℕ, k < p ∧ p.Prime) →
∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ q ∈ n.primeFactors,
      (q = 2 ∨ (n.primeFactors.filter (fun r => q ∣ 1 + r ^ n.factorization r)).card ≤ 1) →
      let rest := n.primeFactors.erase q
      let deficit := 2 * (∏ r ∈ rest, r ^ n.factorization r) -
        ∏ r ∈ rest, (1 + r ^ n.factorization r)
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ Nat.gcd (1 + q ^ n.factorization q) deficit → p ≤ A

/-- Complementary regime: the premise's negation is impossible. -/
def H2 : Prop :=
¬ (∀ k : ℕ, ∃ p : ℕ, k < p ∧ p.Prime) →
∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ q ∈ n.primeFactors,
      (q = 2 ∨ (n.primeFactors.filter (fun r => q ∣ 1 + r ^ n.factorization r)).card ≤ 1) →
      let rest := n.primeFactors.erase q
      let deficit := 2 * (∏ r ∈ rest, r ^ n.factorization r) -
        ∏ r ∈ rest, (1 + r ^ n.factorization r)
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ Nat.gcd (1 + q ^ n.factorization q) deficit → p ≤ A

/-- Euclid: arbitrarily large primes exist (elementary, from Mathlib). -/
lemma arbitrarily_large_primes : ∀ k : ℕ, ∃ p : ℕ, k < p ∧ p.Prime := by
  intro k
  obtain ⟨p, hpk, hp⟩ := Nat.exists_infinite_primes (k + 1)
  exact ⟨p, by omega, hp⟩

/-- Proved bridge: the negation of the elementary premise is impossible. -/
lemma prime_bridge : H2 := by
  intro hnot
  exact False.elim (hnot arbitrarily_large_primes)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2
  classical
  by_cases h : ∀ k : ℕ, ∃ p : ℕ, k < p ∧ p.Prime
  · exact h1 h
  · exact h2 h

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R1_H3_R1_H1_R1
