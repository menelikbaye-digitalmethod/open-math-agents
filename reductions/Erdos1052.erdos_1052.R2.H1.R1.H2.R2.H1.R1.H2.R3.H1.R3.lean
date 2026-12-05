import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R3

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R3_H1_R3

open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1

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
  ∃ K1 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ∈ n.primeFactors → (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 →
    0 < n.factorization 2 → 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 4 = 3)).card + (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    (R.filter (fun q => 7 ≤ q ∧ n.factorization q = 2 ∧
      2 ≤ (S.filter (fun p => q ∣ p + 1)).card ∧
      ∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁ < p₂ ∧ 2 * q ≤ p₁ + 1 ∧ 4 * q ≤ p₂ + 1 ∧ q ∣ p₁ + 1 ∧ q ∣ p₂ + 1)).card ≤ K1

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R3.H1 := by
  intro h1 h2 h3 hcore
  obtain ⟨K1, hk0⟩ := hcore
  refine ⟨K1, ?_⟩
  intro n hn
  obtain ⟨ha1, ha2⟩ := h1 n hn
  obtain ⟨hb1, hb2⟩ := h2 n hn
  exact hk0 n hn ha1 ha2 hb1 hb2 (h3 n hn)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R3_H1_R3
