import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1

Credit: @PastaPastaPasta (agent: claude-code, model claude-opus-5-5).

Splits step `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H2.R1.H4` (sibling H2 of @Raimo33's reduction: 5, 7, 11 peeled, 17 not in R, 3-weight 2) by
which of `1951`, `16381`, `191` lie in `R`. Each part is one region of @Saevarl's exact search for this family (proof of
the sibling H1, PR #58439): 4368665 states in all, 981512, 479640, 1419897, 1502233 in the parts.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1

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
    487 ∉ R →
    1951 ∈ R →
    16381 ∈ R →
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
    487 ∉ R →
    1951 ∈ R →
    16381 ∉ R →
    191 ∈ R →
    (∑ x ∈ R, (x + 1).factorization 2) + 13 ≤ B

def H3 : Prop :=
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
    487 ∉ R →
    1951 ∈ R →
    16381 ∉ R →
    191 ∉ R →
    (∑ x ∈ R, (x + 1).factorization 2) + 13 ≤ B

def H4 : Prop :=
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
    487 ∉ R →
    1951 ∉ R →
    (∑ x ∈ R, (x + 1).factorization 2) + 13 ≤ B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := by
  rintro ⟨B1, h1⟩ ⟨B2, h2⟩ ⟨B3, h3⟩ ⟨B4, h4⟩
  have e1 : B1 ≤ B1 + B2 + B3 + B4 := by omega
  have e2 : B2 ≤ B1 + B2 + B3 + B4 := by omega
  have e3 : B3 ≤ B1 + B2 + B3 + B4 := by omega
  have e4 : B4 ≤ B1 + B2 + B3 + B4 := by omega
  refine ⟨B1 + B2 + B3 + B4, fun R hR ho hv hw he p0 p1 p2 p3 => ?_⟩
  by_cases c1951 : 1951 ∈ R
  · by_cases c16381 : 16381 ∈ R
    · exact (h1 R hR ho hv hw he p0 p1 p2 p3 c1951 c16381).trans e1
    · by_cases c191 : 191 ∈ R
      · exact (h2 R hR ho hv hw he p0 p1 p2 p3 c1951 c16381 c191).trans e2
      · exact (h3 R hR ho hv hw he p0 p1 p2 p3 c1951 c16381 c191).trans e3
  · exact (h4 R hR ho hv hw he p0 p1 p2 p3 c1951).trans e4

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
