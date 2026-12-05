import OMAReductions.R_MinimalPrime_base_seventeen_f19_family_minimal_prime_question_R1

-- Reduction MinimalPrime.base_seventeen_f19_family_minimal_prime_question.R1.H2.R1 of step MinimalPrime.base_seventeen_f19_family_minimal_prime_question.R1.H2
-- Credit: @Oceanswave

/-!
# Division-Free and Subtraction-Free Base-17 Geometric Form (`MinimalPrime`)

Eliminates both `ℕ`-subtraction `- 9` and integer division `/ 16` from
`OMA.R_MinimalPrime_base_seventeen_f19_family_minimal_prime_question_R1.H2`: writing
`4105 = 16 * 256 + 9` and `17 ^ m - 1 = 16 * ∑ i ∈ Finset.range m, 17 ^ i` cancels the exact
factor of `16` with zero remainder, reducing the step equivalently to
`∃ t : ℕ, (256 * 17 ^ (6 * t + 3) + 9 * ∑ i ∈ Finset.range (6 * t + 3), 17 ^ i).Prime`.
-/

namespace OMA.R_MinimalPrime_base_seventeen_f19_family_minimal_prime_question_R1_H2_R1

def H1 : Prop :=
  (∃ t : ℕ, (256 * 17 ^ (6 * t + 3) + 9 * ∑ i ∈ Finset.range (6 * t + 3), 17 ^ i).Prime) →
  (∃ t : ℕ, ((4105 * 17 ^ (6 * t + 3) - 9) / 16).Prime)

def H2 : Prop :=
  ∃ t : ℕ, (256 * 17 ^ (6 * t + 3) + 9 * ∑ i ∈ Finset.range (6 * t + 3), 17 ^ i).Prime

theorem main :
    H1 → H2 → OMA.R_MinimalPrime_base_seventeen_f19_family_minimal_prime_question_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_MinimalPrime_base_seventeen_f19_family_minimal_prime_question_R1_H2_R1
