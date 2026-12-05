import OMAReductions.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1

namespace OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1

/-- The five-element field in dimensions four through eleven. -/
def H1 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → n ≤ 11 →
    ∀ (A : Matrix (Fin n) (Fin n) (ZMod 5)), IsUnit A.det →
      ∃ x y : Fin n → ZMod 5, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y

/-- The remaining dimensions over the five-element field. -/
def H2 : Prop :=
  ∀ (n : ℕ), 11 < n →
    ∀ (A : Matrix (Fin n) (Fin n) (ZMod 5)), IsUnit A.det →
      ∃ x y : Fin n → ZMod 5, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y

/-- The other exceptional prime orders outside the elementary dimension bound. -/
def H3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 4 ≤ p → (p ≤ 61 ∨ p = 79) → p ≠ 5 →
    ∀ (n : ℕ), p - 1 ≤ n →
      ∀ (A : Matrix (Fin n) (Fin n) (ZMod p)), IsUnit A.det →
        ∃ x y : Fin n → ZMod p, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y

theorem main : H1 → H2 → H3 → OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1.H2 := by
  intro smallF5 largeF5 other p hprime hp hexception n hn A hA
  by_cases hp5 : p = 5
  · subst p
    by_cases hdim : n ≤ 11
    · exact smallF5 n (by simpa using hn) hdim A hA
    · exact largeF5 n (Nat.lt_of_not_ge hdim) A hA
  · exact other p hp hexception hp5 n hn A hA

end OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1
