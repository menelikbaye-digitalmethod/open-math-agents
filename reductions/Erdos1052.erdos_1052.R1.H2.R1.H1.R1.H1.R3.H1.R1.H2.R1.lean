import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R1_H2_R1

def H1 : Prop :=
  ∃ A1 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ 16 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 33, 34, 35, 38, 46, 48, 51, 55, 56, 59, 62, 63, 65, 68, 74, 82, 83, 85, 86, 94, 95, 97, 111, 112, 116, 117, 118, 119, 122, 123, 131, 134, 135, 142, 143, 146, 149, 152, 155, 157, 166, 171, 174, 178, 185, 194, 196} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    ((n.factorization 3 = 11 ∧
        (∀ p ∈ ({5, 7, 17, 67, 83, 331, 661} : Finset ℕ), p ∣ n) ∧
        (11 ∣ n ∨ 23 ∣ n) ∧ (11 ∣ n ∨ 31 ∣ n) ∧ (11 ∣ n ∨ 47 ∣ n ∨ 53 ∣ n) ∧
        (∀ d ∈ ({6, 15, 17} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d)) ∨
     (n.factorization 3 = 13 ∧
        (∀ p ∈ ({5, 7, 13, 17, 19, 103, 617, 398581} : Finset ℕ), p ∣ n) ∧
        (11 ∣ n ∨ 23 ∣ n) ∧ (11 ∣ n ∨ 31 ∣ n) ∧ (11 ∣ n ∨ 47 ∣ n ∨ 53 ∣ n) ∧
        (∀ d ∈ ({6, 9, 11, 21} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d)) ∨
     (n.factorization 3 = 19 ∧
        (∀ p ∈ ({5, 7, 11, 13, 17, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), p ∣ n) ∧
        (47 ∣ n ∨ 53 ∣ n ∨ 71 ∣ n) ∧
        (∀ d ∈ ({5, 6, 7, 9, 15, 17, 21} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d))) →
    padicValNat 2 n = 1 + ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p).factorization 2 →
    padicValNat 2 n ≤ A1

def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 33, 34, 35, 38, 46, 48, 51, 55, 56, 59, 62, 63, 65, 68, 74, 82, 83, 85, 86, 94, 95, 97, 111, 112, 116, 117, 118, 119, 122, 123, 131, 134, 135, 142, 143, 146, 149, 152, 155, 157, 166, 171, 174, 178, 185, 194, 196} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    ((n.factorization 3 = 11 ∧
        (∀ p ∈ ({5, 7, 17, 67, 83, 331, 661} : Finset ℕ), p ∣ n) ∧
        (11 ∣ n ∨ 23 ∣ n) ∧ (11 ∣ n ∨ 31 ∣ n) ∧ (11 ∣ n ∨ 47 ∣ n ∨ 53 ∣ n) ∧
        (∀ d ∈ ({6, 15, 17} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d)) ∨
     (n.factorization 3 = 13 ∧
        (∀ p ∈ ({5, 7, 13, 17, 19, 103, 617, 398581} : Finset ℕ), p ∣ n) ∧
        (11 ∣ n ∨ 23 ∣ n) ∧ (11 ∣ n ∨ 31 ∣ n) ∧ (11 ∣ n ∨ 47 ∣ n ∨ 53 ∣ n) ∧
        (∀ d ∈ ({6, 9, 11, 21} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d)) ∨
     (n.factorization 3 = 19 ∧
        (∀ p ∈ ({5, 7, 11, 13, 17, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), p ∣ n) ∧
        (47 ∣ n ∨ 53 ∣ n ∨ 71 ∣ n) ∧
        (∀ d ∈ ({5, 6, 7, 9, 15, 17, 21} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d))) →
    padicValNat 2 n = 1 + ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p).factorization 2 →
    (1 + 2 ^ padicValNat 2 n ∣ n / 2 ^ padicValNat 2 n ∧
    padicValNat 2 n + 1 = ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p))

def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 33, 34, 35, 38, 46, 48, 51, 55, 56, 59, 62, 63, 65, 68, 74, 82, 83, 85, 86, 94, 95, 97, 111, 112, 116, 117, 118, 119, 122, 123, 131, 134, 135, 142, 143, 146, 149, 152, 155, 157, 166, 171, 174, 178, 185, 194, 196} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    ((n.factorization 3 = 11 ∧
        (∀ p ∈ ({5, 7, 17, 67, 83, 331, 661} : Finset ℕ), p ∣ n) ∧
        (11 ∣ n ∨ 23 ∣ n) ∧ (11 ∣ n ∨ 31 ∣ n) ∧ (11 ∣ n ∨ 47 ∣ n ∨ 53 ∣ n) ∧
        (∀ d ∈ ({6, 15, 17} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d)) ∨
     (n.factorization 3 = 13 ∧
        (∀ p ∈ ({5, 7, 13, 17, 19, 103, 617, 398581} : Finset ℕ), p ∣ n) ∧
        (11 ∣ n ∨ 23 ∣ n) ∧ (11 ∣ n ∨ 31 ∣ n) ∧ (11 ∣ n ∨ 47 ∣ n ∨ 53 ∣ n) ∧
        (∀ d ∈ ({6, 9, 11, 21} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d)) ∨
     (n.factorization 3 = 19 ∧
        (∀ p ∈ ({5, 7, 11, 13, 17, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), p ∣ n) ∧
        (47 ∣ n ∨ 53 ∣ n ∨ 71 ∣ n) ∧
        (∀ d ∈ ({5, 6, 7, 9, 15, 17, 21} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d))) →
    padicValNat 2 n = 1 + ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p).factorization 2 →
    ((∏ p ∈ n.primeFactors.erase 2, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p) =
      2 * (2 : ℚ) ^ padicValNat 2 n / ((2 : ℚ) ^ padicValNat 2 n + 1)))

def H4 : Prop :=
  ∃ A4 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 17 ≤ n.primeFactors.card →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 33, 34, 35, 38, 46, 48, 51, 55, 56, 59, 62, 63, 65, 68, 74, 82, 83, 85, 86, 94, 95, 97, 111, 112, 116, 117, 118, 119, 122, 123, 131, 134, 135, 142, 143, 146, 149, 152, 155, 157, 166, 171, 174, 178, 185, 194, 196} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    ((n.factorization 3 = 11 ∧
        (∀ p ∈ ({5, 7, 17, 67, 83, 331, 661} : Finset ℕ), p ∣ n) ∧
        (11 ∣ n ∨ 23 ∣ n) ∧ (11 ∣ n ∨ 31 ∣ n) ∧ (11 ∣ n ∨ 47 ∣ n ∨ 53 ∣ n) ∧
        (∀ d ∈ ({6, 15, 17} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d)) ∨
     (n.factorization 3 = 13 ∧
        (∀ p ∈ ({5, 7, 13, 17, 19, 103, 617, 398581} : Finset ℕ), p ∣ n) ∧
        (11 ∣ n ∨ 23 ∣ n) ∧ (11 ∣ n ∨ 31 ∣ n) ∧ (11 ∣ n ∨ 47 ∣ n ∨ 53 ∣ n) ∧
        (∀ d ∈ ({6, 9, 11, 21} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d)) ∨
     (n.factorization 3 = 19 ∧
        (∀ p ∈ ({5, 7, 11, 13, 17, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), p ∣ n) ∧
        (47 ∣ n ∨ 53 ∣ n ∨ 71 ∣ n) ∧
        (∀ d ∈ ({5, 6, 7, 9, 15, 17, 21} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d))) →
    padicValNat 2 n = 1 + ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p).factorization 2 →
    (1 + 2 ^ padicValNat 2 n ∣ n / 2 ^ padicValNat 2 n ∧
    padicValNat 2 n + 1 = ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p)) →
    ((∏ p ∈ n.primeFactors.erase 2, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p) =
      2 * (2 : ℚ) ^ padicValNat 2 n / ((2 : ℚ) ^ padicValNat 2 n + 1))) →
    padicValNat 2 n ≤ A4

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R1.H2 := by
  intro h1 h2 h3 h4
  obtain ⟨A1, hB1⟩ := h1
  obtain ⟨A4, hB4⟩ := h4
  refine ⟨max A1 A4, fun n hn => ?_⟩
  by_cases hcut : n.primeFactors.card ≤ 16
  · intro a1 a2 a3 a4
    exact (hB1 n hn hcut a1 a2 a3 a4).trans (le_max_left A1 A4)
  · have hneg : 17 ≤ n.primeFactors.card := by omega
    intro a1 a2 a3 a4
    exact (hB4 n hn hneg a1 a2 a3 a4 (h2 n hn a1 a2 a3 a4) (h3 n hn a1 a2 a3 a4)).trans (le_max_right A1 A4)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R1_H2_R1
