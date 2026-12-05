import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1

/- The binary seed and the fixed simple support exclude 24, 28, and 32 by
   a finite reciprocal-mass calculation. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R3

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 24 ≤ padicValNat 2 n →
    n.factorization 3 = 5 → 61^2 ∣ n → 4 ∣ padicValNat 2 n →
    (∀ p : ℕ, (p.Prime ∧ 5 ≤ p ∧ n.factorization p = 1) ↔
      p ∈ ({5,7,11,13,17,19,23,31,37} : Finset ℕ)) →
    36 ≤ padicValNat 2 n

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 36 ≤ padicValNat 2 n →
    n.factorization 3 = 5 → 61^2 ∣ n → 4 ∣ padicValNat 2 n →
    (∀ p : ℕ, (p.Prime ∧ 5 ≤ p ∧ n.factorization p = 1) ↔
      p ∈ ({5,7,11,13,17,19,23,31,37} : Finset ℕ)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1.H1 := by
  intro hSmall hLarge
  obtain ⟨A,hA⟩ := hLarge
  refine ⟨A, ?_⟩
  intro n hn h24 h3 h61 h4 hSupport
  exact hA n hn (hSmall n hn h24 h3 h61 h4 hSupport) h3 h61 h4 hSupport

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R3
