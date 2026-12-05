import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1

/-! Exclude the three possible concentrations of four factors of three among
the ordinary successors. One prime can receive four or exactly three factors,
or two different primes can receive two factors each. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1
open Finset

/-- A single successor cannot receive all four factors of three. -/
def H1 : Prop :=
  ∀ (a : ℕ) (R : Finset ℕ), 262 ≤ a →
    (∀ r ∈ R, 47 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^27*(47+1)*(∏ r ∈ R,(r+1)) =
      2^(a+1)*(3^5*257*37*31*47)*(∏ r ∈ R,r) →
    (∀ r ∈ R, ¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1) →
    (∑ r ∈ R,(r+1).factorization 3)+(47+1 : ℕ).factorization 3=5 →
    ∀r∈R,¬81∣r+1

/-- A successor divisible by 27 cannot receive exactly three factors of three. -/
def H2 : Prop :=
  ∀ (a : ℕ) (R : Finset ℕ), 262 ≤ a →
    (∀ r ∈ R, 47 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^27*(47+1)*(∏ r ∈ R,(r+1)) =
      2^(a+1)*(3^5*257*37*31*47)*(∏ r ∈ R,r) →
    (∀ r ∈ R, ¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1) →
    (∑ r ∈ R,(r+1).factorization 3)+(47+1 : ℕ).factorization 3=5 →
    ∀r∈R,27∣r+1 → 81∣r+1

/-- Two different ordinary primes cannot both have successors divisible by nine. -/
def H3 : Prop :=
  ∀ (a : ℕ) (R : Finset ℕ), 262 ≤ a →
    (∀ r ∈ R, 47 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^27*(47+1)*(∏ r ∈ R,(r+1)) =
      2^(a+1)*(3^5*257*37*31*47)*(∏ r ∈ R,r) →
    (∀ r ∈ R, ¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1) →
    (∑ r ∈ R,(r+1).factorization 3)+(47+1 : ℕ).factorization 3=5 →
    ∀r∈R,∀s∈R,9∣r+1 → 9∣s+1 → r=s

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro four three double a R ha pr bal free total
  have hi := four a R ha pr bal free total
  have mid := three a R ha pr bal free total
  have one := double a R ha pr bal free total
  refine ⟨fun r hr h => hi r hr (mid r hr h),card_le_one.mpr ?_⟩
  intro r hr s hs
  obtain ⟨mr,dr⟩ := mem_filter.mp hr
  obtain ⟨ms,ds⟩ := mem_filter.mp hs
  exact one r mr s ms dr ds

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1
