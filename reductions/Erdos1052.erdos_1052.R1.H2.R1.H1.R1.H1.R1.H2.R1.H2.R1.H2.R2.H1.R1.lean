import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2

/-! This splits the 23-present child of PR #43224. The finite certificate for the first child adapts @aroth01’s search from PR #48667 and the merged Graham chain estimates. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ), p ∣ n) →
    23 ∣ n → ¬ 31 ∣ n → ¬ (47 ∣ n ∧ 53 ∣ n) → ¬ (47 ∣ n ∧ 71 ∣ n) → ¬ (47 ∣ n ∧ 127 ∣ n) →
    (∀ p ∈ ({47, 53, 71, 127} : Finset ℕ), ¬ p ∣ n) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 16 = 8 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 11, 13, 17, 19, 43, 103, 257, 617, 398581} : Finset ℕ), p ∣ n) →
    23 ∣ n → ¬ 31 ∣ n → ¬ (47 ∣ n ∧ 53 ∣ n) → ¬ (47 ∣ n ∧ 71 ∣ n) → ¬ (47 ∣ n ∧ 127 ∣ n) →
    (∃ p ∈ ({47, 53, 71, 127} : Finset ℕ), p ∣ n) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro hNone hSome
  obtain ⟨A, hA⟩ := hNone
  obtain ⟨B, hB⟩ := hSome
  refine ⟨max A B, ?_⟩
  intro n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther h4753 h4771 h47127
  classical
  by_cases hx : ∀ p ∈ ({47, 53, 71, 127} : Finset ℕ), ¬ p ∣ n
  · exact (hA n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther h4753 h4771 h47127 hx).trans (Nat.le_max_left A B)
  · push Not at hx
    exact (hB n hUnitary hOdd h13 h8 h262 hSieve hCore hMember hOther h4753 h4771 h47127 hx).trans (Nat.le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1
