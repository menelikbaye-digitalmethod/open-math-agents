import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2

/-! If 3 is the only repeated odd prime, separate the support according to 5 and 7.
The exponents 5, 7, 11, 13, and 19 already satisfy a common bound. The two
remaining branches retain the parent's sieve and allow any binary exponent. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    5 ∣ n ∨ 7 ∣ n

def H2 : Prop :=
  ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    41 ≤ n.factorization 3 →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) →
    5 ∣ n → n.factorization 3 ≤ E

def H3 : Prop :=
  ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    41 ≤ n.factorization 3 →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) →
    ¬ 5 ∣ n → 7 ∣ n → n.factorization 3 ≤ E

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2.H1 := by
  rintro support ⟨E₅, bound₅⟩ ⟨E₇, bound₇⟩
  refine ⟨max 19 (max E₅ E₇), ?_⟩
  intro n unitary sole cases sieve
  by_cases large : 41 ≤ n.factorization 3
  · by_cases five : 5 ∣ n
    · exact le_trans (bound₅ n unitary sole large sieve five)
        (le_trans (le_max_left _ _) (le_max_right _ _))
    · have seven := (support n unitary sole).resolve_left five
      exact le_trans (bound₇ n unitary sole large sieve five seven)
        (le_trans (le_max_right _ _) (le_max_right _ _))
  · have small : n.factorization 3 ≤ 19 := by omega
    exact small.trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H1_R1
