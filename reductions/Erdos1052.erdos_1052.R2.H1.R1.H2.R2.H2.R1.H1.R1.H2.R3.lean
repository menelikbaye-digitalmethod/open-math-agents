import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1_H2_R3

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
  ∃ Q2 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ∈ n.primeFactors → (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 →
    0 < n.factorization 2 → 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 4 = 3)).card + (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → ∀ q ∈ R, 5 ≤ q → 2 ≤ n.factorization q →
      n.factorization q = ∑ p ∈ S.filter (fun p => q ∣ p + 1), (p + 1).factorization q →
      ((∃ p ∈ S, 2 * q ^ (n.factorization q) ∣ p + 1 ∧ 2 * q ^ 2 ≤ p + 1) ∨
        (∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁ < p₂ ∧ 2 * q ∣ p₁ + 1 ∧ 2 * q ∣ p₂ + 1 ∧ 4 * q ≤ p₂ + 1)) → q ≤ Q2

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 hcore
  obtain ⟨Q2, hk0⟩ := hcore
  refine ⟨Q2, ?_⟩
  intro n hn
  obtain ⟨ha1, ha2⟩ := h1 n hn
  obtain ⟨hb1, hb2⟩ := h2 n hn
  exact hk0 n hn ha1 ha2 hb1 hb2 (h3 n hn)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1_H2_R3
