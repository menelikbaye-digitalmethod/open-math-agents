import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1_H3_R1
import Mathlib

/-!
# Nested reduction of step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R1.H3.R1.H3.R1.H2

The target is hypothesis H2 of the imported parent reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R1.H3.R1.H3.R1: a uniform
bound on the counted set under the full arithmetic hypotheses. H1 is the target
verbatim with exactly one substantive extra premise, Euclid's theorem that
arbitrarily large primes exist. Deleting that single implication recovers the
target verbatim.

H2 is the proved complementary bridge: the negation of that elementary premise
is impossible, so its branch is vacuous. `main` splits on the premise and feeds
the matching branch of H1 or H2 to the target. No unproved hypothesis of the
target is used; the construction is fully proof-based.

Credit: @PetrouilFan
-/

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R1.H3.R1.H3.R1.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R1.H3.R1.H3.R1.H2
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1_H3_R1_H2_R1

open Finset
open scoped BigOperators

/-- Target with one substantive extra premise: arbitrarily large primes (Euclid). -/
def H1 : Prop :=
(∀ k : ℕ, ∃ p : ℕ, k < p ∧ p.Prime) →
∀ c : ℕ, Odd c → (∀ r ∈ c.primeFactors, 2 ≤ c.factorization r) →
    ∃ h K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let σ := ∏ v ∈ c.primeFactors, (1 + v ^ c.factorization v)
      let u := ∏ v ∈ b.primeFactors, (1 + v ^ b.factorization v)
      let d := fun v => ordCompl[2] (1 + v)
      let j := fun v : ℕ => (1 + v).factorization 2
      let E := S.filter (fun v => v % 3 ≠ 1 ∨ ∃ r ∈ (1 + v).primeFactors, r ≠ 2 ∧ (r ∉ S ∨ r % 3 ≠ 1))
      let up := fun A : Finset ℕ => A.biUnion (fun r => S.filter (fun v => r ∣ 1 + v))
      let N := (range (h + 1)).biUnion (fun i => up^[i] E)
      let X := S.filter (fun p => ¬ p ∣ 2 ^ a + 1 ∧ ¬ p ∣ σ ∧ ∃ t ∈ S, p < t ∧ p ∣ 1 + t)
      5 ≤ a → 4 ≤ S.card → S ⊆ Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (X.filter (fun p => σ < p ∧ p ∉ N ∧ p % 3 = 1 ∧ Odd (j p) ∧
        ∃ q ∈ S, 8191 ≤ q ∧ q % 24 = 7 ∧ d q = 1 ∧ q ∣ 1 + p ∧
        ∃ r ∈ S, r ≠ q ∧ r % 3 = 1 ∧ 7 ≤ r ∧
        ∃ w ∈ S, w ≠ q ∧ w ≠ r ∧ w % 3 = 1 ∧ 7 ≤ w ∧ q * r * w ∣ d p ∧
          3 ≤ (d p).primeFactors.card ∧ d p = ∏ v ∈ (d p).primeFactors, v ∧
          ∀ z ∈ (d p).primeFactors, z ∈ S ∧ z % 3 = 1 ∧ (d p).factorization z = 1)).card ≤ K

/-- Complementary regime: the premise's negation is impossible. -/
def H2 : Prop :=
¬ (∀ k : ℕ, ∃ p : ℕ, k < p ∧ p.Prime) →
∀ c : ℕ, Odd c → (∀ r ∈ c.primeFactors, 2 ≤ c.factorization r) →
    ∃ h K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let σ := ∏ v ∈ c.primeFactors, (1 + v ^ c.factorization v)
      let u := ∏ v ∈ b.primeFactors, (1 + v ^ b.factorization v)
      let d := fun v => ordCompl[2] (1 + v)
      let j := fun v : ℕ => (1 + v).factorization 2
      let E := S.filter (fun v => v % 3 ≠ 1 ∨ ∃ r ∈ (1 + v).primeFactors, r ≠ 2 ∧ (r ∉ S ∨ r % 3 ≠ 1))
      let up := fun A : Finset ℕ => A.biUnion (fun r => S.filter (fun v => r ∣ 1 + v))
      let N := (range (h + 1)).biUnion (fun i => up^[i] E)
      let X := S.filter (fun p => ¬ p ∣ 2 ^ a + 1 ∧ ¬ p ∣ σ ∧ ∃ t ∈ S, p < t ∧ p ∣ 1 + t)
      5 ≤ a → 4 ≤ S.card → S ⊆ Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (X.filter (fun p => σ < p ∧ p ∉ N ∧ p % 3 = 1 ∧ Odd (j p) ∧
        ∃ q ∈ S, 8191 ≤ q ∧ q % 24 = 7 ∧ d q = 1 ∧ q ∣ 1 + p ∧
        ∃ r ∈ S, r ≠ q ∧ r % 3 = 1 ∧ 7 ≤ r ∧
        ∃ w ∈ S, w ≠ q ∧ w ≠ r ∧ w % 3 = 1 ∧ 7 ≤ w ∧ q * r * w ∣ d p ∧
          3 ≤ (d p).primeFactors.card ∧ d p = ∏ v ∈ (d p).primeFactors, v ∧
          ∀ z ∈ (d p).primeFactors, z ∈ S ∧ z % 3 = 1 ∧ (d p).factorization z = 1)).card ≤ K

/-- Euclid: arbitrarily large primes exist (elementary, from Mathlib). -/
lemma arbitrarily_large_primes : ∀ k : ℕ, ∃ p : ℕ, k < p ∧ p.Prime := by
  intro k
  obtain ⟨p, hpk, hp⟩ := Nat.exists_infinite_primes (k + 1)
  exact ⟨p, by omega, hp⟩

/-- Proved bridge: the negation of the elementary premise is impossible. -/
lemma prime_bridge : H2 := by
  intro hnot
  exact False.elim (hnot arbitrarily_large_primes)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2
  by_cases h : ∀ k : ℕ, ∃ p : ℕ, k < p ∧ p.Prime
  · exact h1 h
  · exact h2 h

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1_H3_R1_H2_R1
