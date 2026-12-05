import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R3

open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ∈ n.primeFactors ∧ (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n.factorization 2 ∧ 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2

def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 4 = 3)).card +
      (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ∈ n.primeFactors → (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 →
    0 < n.factorization 2 → 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 4 = 3)).card + (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    (∀ w ∈ S, 2100 ≤ w ∧ ¬ 3 ∣ 1 + w ^ n.factorization w) →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧ 55 ≤ q ∧ q % 42 = 13 ∧ 7 ∣ 1 + q ∧
      ∀ r ∈ n.primeFactors.erase q, ¬ 7 ∣ 1 + r ^ n.factorization r) →
    (∃ z ∈ S, 2113 ≤ z ∧ z % 6 = 1 ∧ 3 ≤ n.factorization z ∧ Odd (n.factorization z) ∧
      1 + z ∣ 2 * n ∧ 19 ∣ 1 + z ^ n.factorization z ∧
      ∀ r ∈ n.primeFactors.erase z, ¬ 19 ∣ 1 + r ^ n.factorization r) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R2.H2 := by
  intro h1 h2 h3 hcore
  obtain ⟨A, hk0⟩ := hcore
  refine ⟨A, ?_⟩
  intro n hn
  obtain ⟨ha1, ha2⟩ := h1 n hn
  obtain ⟨hb1, hb2⟩ := h2 n hn
  exact hk0 n hn ha1 ha2 hb1 hb2 (h3 n hn)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R2_H2_R3
