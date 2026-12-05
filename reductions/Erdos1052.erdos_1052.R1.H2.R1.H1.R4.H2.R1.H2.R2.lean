import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1_H2_R2

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n.factorization 2 ∧ 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2

def H2 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n.factorization 2 → 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    n / 2 ^ padicValNat 2 n ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1.H2 := by
  rintro hinv ⟨M, hM⟩
  refine ⟨M, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hinv n hn
  exact hM n hn h1 h2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1_H2_R2
