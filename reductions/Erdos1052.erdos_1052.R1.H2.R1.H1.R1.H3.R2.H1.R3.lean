import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H1_R3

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
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ A

-- Bound the exponent of the fixed least repeated odd prime with bounded repeated support.

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2.H1 := by
  intro h1 h2 h3 hcore
  obtain ⟨A, hk0⟩ := hcore
  refine ⟨A, ?_⟩
  intro n hn
  obtain ⟨ha1, ha2⟩ := h1 n hn
  obtain ⟨hb1, hb2⟩ := h2 n hn
  exact hk0 n hn ha1 ha2 hb1 hb2 (h3 n hn)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H1_R3
