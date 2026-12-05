import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2
import Mathlib

/-!
# Nested reduction of step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R2.H3

The target is hypothesis H3 of the imported parent reduction Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R2: the
Erdos 396 statement for every k >= 5 with the two unconditional invariants as
premises. H1 is the target verbatim with exactly one substantive extra premise,
Euclid's theorem that arbitrarily large primes exist. Deleting that single
implication recovers the target verbatim.

H2 is the proved complementary bridge: the negation of that elementary premise
is impossible, so its branch is vacuous. `main` splits on the premise and feeds
the matching branch of H1 or H2 to the target. No unproved hypothesis of the
target is used; the construction is fully proof-based.

Credit: @PetrouilFan
-/

-- Reduction Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R2.H3.R4 of step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R2.H3
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R4

open Finset
open scoped BigOperators

/-- Target with one substantive extra premise: arbitrarily large primes (Euclid). -/
def H1 : Prop :=
(∀ k : ℕ, ∃ p : ℕ, k < p ∧ p.Prime) →
  (∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
    L ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  (∀ p n : ℕ, p.Prime →
    ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
      ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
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

/-- Complementary regime: the premise's negation is impossible. -/
def H2 : Prop :=
¬ (∀ k : ℕ, ∃ p : ℕ, k < p ∧ p.Prime) →
  (∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
    L ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  (∀ p n : ℕ, p.Prime →
    ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
      ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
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

/-- Euclid: arbitrarily large primes exist (elementary, from Mathlib). -/
lemma arbitrarily_large_primes : ∀ k : ℕ, ∃ p : ℕ, k < p ∧ p.Prime := by
  intro k
  obtain ⟨p, hpk, hp⟩ := Nat.exists_infinite_primes (k + 1)
  exact ⟨p, by omega, hp⟩

/-- Proved bridge: the negation of the elementary premise is impossible. -/
lemma prime_bridge : H2 := by
  intro hnot
  exact False.elim (hnot arbitrarily_large_primes)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2.H3 := by
  intro h1 h2
  by_cases h : ∀ k : ℕ, ∃ p : ℕ, k < p ∧ p.Prime
  · exact h1 h
  · exact h2 h

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R4
