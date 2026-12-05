import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2_H2_R1
import Mathlib.Tactic

/-!
Separate the finite search at two families of candidate prefixes.
For the larger family, the sixth component gives a further division.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2_H2_R1_H1_R1

/-- Exclude eleven components outside the two specified initial lists. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let xs := (n.primeFactors.image fun p => p ^ n.factorization p).sort
    ¬ [3, 5, 7, 13, 67] <+: xs → ¬ [3, 5, 7, 13, 79] <+: xs → n.primeFactors.card ≠ 11

/-- Exclude the specified prefix followed by a component at most 1543. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let xs := (n.primeFactors.image fun p => p ^ n.factorization p).sort
    [3, 5, 7, 13, 67] <+: xs → (xs[5]?).getD 0 ≤ 1543 → n.primeFactors.card ≠ 11

/-- Exclude the specified prefix followed by a component above 1543. -/
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let xs := (n.primeFactors.image fun p => p ^ n.factorization p).sort
    [3, 5, 7, 13, 67] <+: xs → 1543 < (xs[5]?).getD 0 → n.primeFactors.card ≠ 11

/-- Exclude eleven components in the second specified initial list. -/
def H4 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let xs := (n.primeFactors.image fun p => p ^ n.factorization p).sort
    [3, 5, 7, 13, 79] <+: xs → n.primeFactors.card ≠ 11

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2_H2_R1.H1 := by
  intro h₁ h₂ h₃ h₄ n hn
  let xs := (n.primeFactors.image fun p => p ^ n.factorization p).sort
  by_cases h : [3, 5, 7, 13, 67] <+: xs
  · rcases le_or_gt ((xs[5]?).getD 0) 1543 with hlo | hhi
    · exact h₂ n hn h hlo
    · exact h₃ n hn h hhi
  · by_cases h' : [3, 5, 7, 13, 79] <+: xs
    · exact h₄ n hn h'
    · exact h₁ n hn h h'

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2_H2_R1_H1_R1
