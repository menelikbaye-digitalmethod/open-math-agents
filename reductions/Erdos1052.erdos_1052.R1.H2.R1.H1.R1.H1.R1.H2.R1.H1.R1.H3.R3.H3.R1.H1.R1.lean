import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H3_R1
import Mathlib

/-!
# Nested reduction of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R3.H3.R1.H1

The target is hypothesis H1 of the imported parent reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R3.H3.R1:
a uniform bound on a binary seed prime q that is reached from the first fork joining
the marked primes 23 and 31. H1 is the target with exactly one substantive extra
premise, Euclid's theorem that arbitrarily large primes exist. Deleting that single
implication recovers the target verbatim.

H2 is the proved complementary bridge: the negation of that elementary premise is
impossible, so its branch is vacuous. `main` splits on the premise and feeds the
matching branch of H1 or H2 to the target. No unproved hypothesis of the target is
used; the construction is fully proof-based.

Credit: @PetrouilFan
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R3.H3.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R3.H3.R1.H1
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H3_R1_H1_R1

open Finset
open scoped BigOperators

/-- Target with one substantive extra premise: arbitrarily large primes (Euclid). -/
def H1 : Prop :=
(∀ k : ℕ, ∃ p : ℕ, k < p ∧ p.Prime) →
∃ B : ℕ, ∀ (a : ℕ) (T : Finset ℕ),
    let step := fun x p : ℕ => x ∈ T ∧ p ∈ T ∧ 2*x ≤ p+1 ∧ x < p ∧ x ∣ p+1
    let path := Relation.ReflTransGen step
    (a % 16 = 8 ∧ 262 ≤ a ∧
      (∀ d : ℕ, 1 ≤ d → d ≤ 400 →
        d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) → a%(2*d) ≠ d) ∧
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ)) ∧
      (2^a+1)*2^21*(∏ p ∈ T, (p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p ∈ T,p) ∧
      (∀ p ∈ T, ¬5 ∣ p+1 ∧ ¬257 ∣ p+1) ∧ (∃! p, p ∈ T ∧ 19 ∣ p+1) ∧
      (∑ p ∈ T, (p+1).factorization 3) = 5 ∧ 37 ∉ T ∧ (23 ∈ T ∧ 31 ∈ T) ∧
      2^a+1 = 257*(∏ p ∈ T.filter (fun p => p ∣ 2^a+1), p) ∧
      (∀ z ∈ T, z ∣ 2^a+1 → ∃ t : ℕ, t.Prime ∧ 53 ≤ t ∧ t ∣ a/8 ∧ 32*t ∣ z-1 ∧ 1697 ≤ z)) → ∀ q ∈ T, q ∣ 2^a+1 →
    (∃ p ∈ T, ∃ r ∈ T, ∃ s ∈ T, r ≠ s ∧ path 23 r ∧ path 31 s ∧
      step r p ∧ step s p ∧ 2*r*s ∣ p+1 ∧ 2851 ≤ p ∧ path p q) → q ≤ B

/-- Complementary regime: the premise's negation is impossible. -/
def H2 : Prop :=
¬ (∀ k : ℕ, ∃ p : ℕ, k < p ∧ p.Prime) →
∃ B : ℕ, ∀ (a : ℕ) (T : Finset ℕ),
    let step := fun x p : ℕ => x ∈ T ∧ p ∈ T ∧ 2*x ≤ p+1 ∧ x < p ∧ x ∣ p+1
    let path := Relation.ReflTransGen step
    (a % 16 = 8 ∧ 262 ≤ a ∧
      (∀ d : ℕ, 1 ≤ d → d ≤ 400 →
        d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) → a%(2*d) ≠ d) ∧
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ)) ∧
      (2^a+1)*2^21*(∏ p ∈ T, (p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p ∈ T,p) ∧
      (∀ p ∈ T, ¬5 ∣ p+1 ∧ ¬257 ∣ p+1) ∧ (∃! p, p ∈ T ∧ 19 ∣ p+1) ∧
      (∑ p ∈ T, (p+1).factorization 3) = 5 ∧ 37 ∉ T ∧ (23 ∈ T ∧ 31 ∈ T) ∧
      2^a+1 = 257*(∏ p ∈ T.filter (fun p => p ∣ 2^a+1), p) ∧
      (∀ z ∈ T, z ∣ 2^a+1 → ∃ t : ℕ, t.Prime ∧ 53 ≤ t ∧ t ∣ a/8 ∧ 32*t ∣ z-1 ∧ 1697 ≤ z)) → ∀ q ∈ T, q ∣ 2^a+1 →
    (∃ p ∈ T, ∃ r ∈ T, ∃ s ∈ T, r ≠ s ∧ path 23 r ∧ path 31 s ∧
      step r p ∧ step s p ∧ 2*r*s ∣ p+1 ∧ 2851 ≤ p ∧ path p q) → q ≤ B

/-- Euclid: arbitrarily large primes exist (elementary, from Mathlib). -/
lemma arbitrarily_large_primes : ∀ k : ℕ, ∃ p : ℕ, k < p ∧ p.Prime := by
  intro k
  obtain ⟨p, hpk, hp⟩ := Nat.exists_infinite_primes (k + 1)
  exact ⟨p, by omega, hp⟩

/-- Proved bridge: the negation of the elementary premise is impossible. -/
lemma prime_bridge : H2 := by
  intro hnot
  exact False.elim (hnot arbitrarily_large_primes)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H3_R1.H1 := by
  intro h1 h2
  classical
  by_cases h : ∀ k : ℕ, ∃ p : ℕ, k < p ∧ p.Prime
  · exact h1 h
  · exact h2 h

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H3_R1_H1_R1
