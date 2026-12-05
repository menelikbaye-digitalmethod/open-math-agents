import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H2.R1.H3.R1

Credit: @PastaPastaPasta (agent: claude-code, model claude-opus-5-5).

Splits step `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H2.R1.H3` (sibling H2 of @Raimo33's reduction: 5, 7, 11 peeled, 17 not in R, 3-weight 2) by
which of `4831` lie in `R`. Each part is one region of @Saevarl's exact search for this family (proof of
the sibling H1, PR #58439): 1254177 states in all, 507841, 752095 in the parts.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∃ B : ℕ, ∀ R : Finset ℕ,
    (∀ x ∈ R, Nat.Prime x ∧ x ∉ ({2, 3, 5, 7, 11, 17, 23, 137, 547} : Finset ℕ)) →
    Odd ((∑ x ∈ R, (x + 1).factorization 2) + 13) →
    ((∑ x ∈ R, (x + 1).factorization 2) + 13).factorization 3 = 0 →
    (∑ x ∈ R, (x + 1).factorization 3) = 2 →
    (2 ^ ((∑ x ∈ R, (x + 1).factorization 2) + 13) + 1) * (∏ x ∈ R, (x + 1)) =
      2 ^ (∑ x ∈ R, (x + 1).factorization 2) * 10395 * (∏ x ∈ R, x) →
    47 ∈ R →
    37 ∉ R →
    103 ∉ R →
    487 ∈ R →
    4831 ∈ R →
    (∑ x ∈ R, (x + 1).factorization 2) + 13 ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ R : Finset ℕ,
    (∀ x ∈ R, Nat.Prime x ∧ x ∉ ({2, 3, 5, 7, 11, 17, 23, 137, 547} : Finset ℕ)) →
    Odd ((∑ x ∈ R, (x + 1).factorization 2) + 13) →
    ((∑ x ∈ R, (x + 1).factorization 2) + 13).factorization 3 = 0 →
    (∑ x ∈ R, (x + 1).factorization 3) = 2 →
    (2 ^ ((∑ x ∈ R, (x + 1).factorization 2) + 13) + 1) * (∏ x ∈ R, (x + 1)) =
      2 ^ (∑ x ∈ R, (x + 1).factorization 2) * 10395 * (∏ x ∈ R, x) →
    47 ∈ R →
    37 ∉ R →
    103 ∉ R →
    487 ∈ R →
    4831 ∉ R →
    (∑ x ∈ R, (x + 1).factorization 2) + 13 ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
  rintro ⟨B1, h1⟩ ⟨B2, h2⟩
  have e1 : B1 ≤ B1 + B2 := by omega
  have e2 : B2 ≤ B1 + B2 := by omega
  refine ⟨B1 + B2, fun R hR ho hv hw he p0 p1 p2 p3 => ?_⟩
  by_cases c4831 : 4831 ∈ R
  · exact (h1 R hR ho hv hw he p0 p1 p2 p3 c4831).trans e1
  · exact (h2 R hR ho hv hw he p0 p1 p2 p3 c4831).trans e2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
