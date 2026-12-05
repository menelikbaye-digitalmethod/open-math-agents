import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1

/-! Classify the third ordinary prime in each permitted distribution of the four remaining factors of three. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1
open Finset

/-- The first three ordinary primes either have the required form or give one of two explicit exceptional triples. -/
def H1 : Prop :=
  ∀ (a : ℕ) (R : Finset ℕ), 262 ≤ a →
    (∀ r ∈ R, 47 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^27*(47+1)*(∏ r ∈ R,(r+1)) =
      2^(a+1)*(3^5*257*37*31*47)*(∏ r ∈ R,r) →
    (∀ r ∈ R, ¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1) →
    (∑ r ∈ R,(r+1).factorization 3)+(47+1 : ℕ).factorization 3=5 →
    ((∀ r ∈ R, ¬27∣r+1) ∧ (R.filter (fun r => 9∣r+1)).card≤1) →
    (∃i j : ℕ, (i,j)∈({(61,71),(61,73),(71,73)} : Finset (ℕ×ℕ)) ∧ R.filter (·≤127)=({i,j,127}:Finset ℕ)) ∨
      ((R.filter (fun r => 9∣r+1)).card=1 ∧ R.filter (·≤73)=({61,71,73}:Finset ℕ)) ∨
      ((∀r∈R,¬9∣r+1) ∧ R.filter (·≤191)=({61,73,191}:Finset ℕ))

/-- With exactly one successor divisible by nine, the three ordinary primes up to 73 cannot be 61, 71 and 73. -/
def H2 : Prop :=
  ∀ (a : ℕ) (R : Finset ℕ), 262 ≤ a →
    (∀ r ∈ R, 47 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^27*(47+1)*(∏ r ∈ R,(r+1)) =
      2^(a+1)*(3^5*257*37*31*47)*(∏ r ∈ R,r) →
    (∀ r ∈ R, ¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1) →
    (∑ r ∈ R,(r+1).factorization 3)+(47+1 : ℕ).factorization 3=5 →
    (∀r∈R,¬27∣r+1) → (R.filter (fun r => 9∣r+1)).card=1 →
    R.filter (·≤73)≠({61,71,73}:Finset ℕ)

/-- When no successor is divisible by nine, 61, 73 and 191 cannot be the three ordinary primes up to 191. -/
def H3 : Prop :=
  ∀ (a : ℕ) (R : Finset ℕ), 262 ≤ a →
    (∀ r ∈ R, 47 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^27*(47+1)*(∏ r ∈ R,(r+1)) =
      2^(a+1)*(3^5*257*37*31*47)*(∏ r ∈ R,r) →
    (∀ r ∈ R, ¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1) →
    (∑ r ∈ R,(r+1).factorization 3)+(47+1 : ℕ).factorization 3=5 →
    (∀r∈R,¬9∣r+1) →
    R.filter (·≤191)≠({61,73,191}:Finset ℕ)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1.H3 := by
  intro classify mixed single a R ha pr bal free budget quota
  rcases classify a R ha pr bal free budget quota with yes|⟨one,triple⟩|⟨absent,triple⟩
  · exact yes
  · exact (mixed a R ha pr bal free budget quota.1 one triple).elim
  · exact (single a R ha pr bal free budget absent triple).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1
