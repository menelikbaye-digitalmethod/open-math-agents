import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1
import Mathlib

/-! 4-way number-theoretic case decomposition of Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R1.H3.R1.H2 via 2-adic valuation accounting and modular seed divisibility. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R2

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  (Odd (n.factorization 2) ∧ ¬ 3 ∣ n) →
  0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    let a := n.factorization 2
    let s := a.factorization 2
    let F := 2 ^ (2 ^ s) + 1
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    (∃ p : ℕ, p.Prime ∧ p ∣ F ∧ ∃ q ∈ n.primeFactors.erase 2, p ∣ 1 + q ^ n.factorization q) → s ≤ K

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  (n.factorization 2 + 1 < (n.primeFactors.erase 2).card + (n.primeFactors.filter (fun p => p ≠ 2 ∧ p % 4 = 3 ∧ Odd (n.factorization p))).card) →
  0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    let a := n.factorization 2
    let s := a.factorization 2
    let F := 2 ^ (2 ^ s) + 1
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    (∃ p : ℕ, p.Prime ∧ p ∣ F ∧ ∃ q ∈ n.primeFactors.erase 2, p ∣ 1 + q ^ n.factorization q) → s ≤ K

def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  (n.factorization 2 % 4 = 2 ∧ ¬ 5 ∣ n) →
  0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    let a := n.factorization 2
    let s := a.factorization 2
    let F := 2 ^ (2 ^ s) + 1
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    (∃ p : ℕ, p.Prime ∧ p ∣ F ∧ ∃ q ∈ n.primeFactors.erase 2, p ∣ 1 + q ^ n.factorization q) → s ≤ K

def H4 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  (Odd (n.factorization 2) → 3 ∣ n) → ((n.primeFactors.erase 2).card + (n.primeFactors.filter (fun p => p ≠ 2 ∧ p % 4 = 3 ∧ Odd (n.factorization p))).card ≤ n.factorization 2 + 1) → (n.factorization 2 % 4 = 2 → 5 ∣ n) →
  0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    let a := n.factorization 2
    let s := a.factorization 2
    let F := 2 ^ (2 ^ s) + 1
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    (∃ p : ℕ, p.Prime ∧ p ∣ F ∧ ∃ q ∈ n.primeFactors.erase 2, p ∣ 1 + q ^ n.factorization q) → s ≤ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4
  unfold H1 at h1; unfold H2 at h2; unfold H3 at h3; unfold H4 at h4
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1.H2
  dsimp only at h1 h2 h3 h4 ⊢
  repeat (intro y; specialize h1 y; specialize h2 y; specialize h3 y; specialize h4 y)
  obtain ⟨C1, hC1⟩ := h1
  obtain ⟨C2, hC2⟩ := h2
  obtain ⟨C3, hC3⟩ := h3
  obtain ⟨C4, hC4⟩ := h4
  refine ⟨max (max C1 C2) (max C3 C4), fun n hn => ?_⟩
  by_cases hc1 : (Odd (n.factorization 2) ∧ ¬ 3 ∣ n)
  · have h := hC1 n hn hc1
    repeat (intro x; specialize h x)
    exact le_trans h (le_trans (le_max_left _ _) (le_max_left _ _))
  · by_cases hc2 : (n.factorization 2 + 1 < (n.primeFactors.erase 2).card + (n.primeFactors.filter (fun p => p ≠ 2 ∧ p % 4 = 3 ∧ Odd (n.factorization p))).card)
    · have h := hC2 n hn hc2
      repeat (intro x; specialize h x)
      exact le_trans h (le_trans (le_max_right _ _) (le_max_left _ _))
    · by_cases hc3 : (n.factorization 2 % 4 = 2 ∧ ¬ 5 ∣ n)
      · have h := hC3 n hn hc3
        repeat (intro x; specialize h x)
        exact le_trans h (le_trans (le_max_left _ _) (le_max_right _ _))
      · have h := hC4 n hn (fun ho => not_not.mp fun hn3 => hc1 ⟨ho, hn3⟩) (Nat.not_lt.mp hc2) (fun hm => not_not.mp fun hnd => hc3 ⟨hm, hnd⟩)
        repeat (intro x; specialize h x)
        exact le_trans h (le_trans (le_max_right _ _) (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R2
