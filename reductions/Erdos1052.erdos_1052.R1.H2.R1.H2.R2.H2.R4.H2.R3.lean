import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R4
import Mathlib

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R4_H2_R3

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < padicValNat 2 n ∧ 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n

def H2 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    n / 2 ^ padicValNat 2 n ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R4.H2 := by
  rintro hseed ⟨M, hM⟩
  refine ⟨M, ?_⟩
  intro n hn hsq S hS h3 h4 h5 h6 h7
  obtain ⟨hvpos, hdvd⟩ := hseed n hn
  exact hM n hn hvpos hdvd hsq S hS h3 h4 h5 h6 h7

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R4_H2_R3
