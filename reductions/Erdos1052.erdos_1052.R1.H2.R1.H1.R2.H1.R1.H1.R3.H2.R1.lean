import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R3
import Mathlib

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R3_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    1 ≤ n.factorization 2 ∧ 0 < padicValNat 2 n ∧
    (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 = n.factorization 2 + 1) ∧
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      n.factorization 2 + 1

def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    S.Nonempty ∧ 2 ≤ (n.primeFactors.erase 2).card ∧
    n / 2 ^ padicValNat 2 n = ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p

def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    (∀ q : ℕ, q.Prime → q ∣ 1 + 2 ^ n.factorization 2 →
      2 ^ ((n.factorization 2).factorization 2 + 1) ∣ q - 1 ∧ q ∈ n.primeFactors.erase 2) ∧
    (((n.primeFactors.erase 2).filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card +
      (1 + 2 ^ n.factorization 2).factorization 3 ≤ n.factorization 3)

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    1 ≤ n.factorization 2 →
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      n.factorization 2 + 1 →
    S.Nonempty → 2 ≤ (n.primeFactors.erase 2).card →
    (∀ q : ℕ, q.Prime → q ∣ 1 + 2 ^ n.factorization 2 →
      2 ^ ((n.factorization 2).factorization 2 + 1) ∣ q - 1 ∧ q ∈ n.primeFactors.erase 2) →
    (((n.primeFactors.erase 2).filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card +
      (1 + 2 ^ n.factorization 2).factorization 3 ≤ n.factorization 3) →
    n.factorization 2 ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R3.H2 := by
  intro h1 h2 h3 h4
  obtain ⟨A, hA⟩ := h4
  refine ⟨A, ?_⟩
  intro n hn hnsq S hS hbad
  obtain ⟨ha1, ha0, _, hcard4⟩ := h1 n hn hnsq
  obtain ⟨hSne, h2c, _⟩ := h2 n hn ha0 hnsq S hS
  obtain ⟨hferm, hmod3⟩ := h3 n hn ha1
  exact hA n hn hnsq S hS hbad ha1 hcard4 hSne h2c hferm hmod3

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R3_H2_R1
