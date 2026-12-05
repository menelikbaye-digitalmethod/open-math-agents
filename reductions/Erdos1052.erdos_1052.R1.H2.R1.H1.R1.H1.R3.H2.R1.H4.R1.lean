import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R1_H4_R1

def H1 : Prop :=
  ∃ A1 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ 16 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    42 ≤ n.factorization 3 → n.factorization 3 % 4 = 2 →
    (∀ d ∈ ({58, 74, 86, 134, 146, 194, 218, 226, 254, 262, 326, 386, 394, 398, 478, 482} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    16 ∣ padicValNat 2 n →
    (padicValNat 2 n % 32 = 16 → ∀ q ∈ ({7, 11, 83, 331, 65537} : Finset ℕ), q ∣ n) →
    (padicValNat 2 n % 32 = 16 ∨ 128 ∣ padicValNat 2 n) →
    (∀ d ∈ ({2, 9, 11, 12, 13, 20, 21, 24, 25, 29, 32, 35, 44, 48, 51, 56, 59, 64, 68, 69, 73, 76, 83, 85, 89, 95, 97, 111, 112, 113, 115, 116, 119, 123, 131, 133, 137, 149, 152, 155, 157, 173, 181, 185, 196, 200} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    5 ∣ 1 + 3 ^ n.factorization 3 → 5 ∣ n →
    padicValNat 2 n = ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p).factorization 2 →
    padicValNat 2 n ≤ A1

def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    42 ≤ n.factorization 3 → n.factorization 3 % 4 = 2 →
    (∀ d ∈ ({58, 74, 86, 134, 146, 194, 218, 226, 254, 262, 326, 386, 394, 398, 478, 482} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    16 ∣ padicValNat 2 n →
    (padicValNat 2 n % 32 = 16 → ∀ q ∈ ({7, 11, 83, 331, 65537} : Finset ℕ), q ∣ n) →
    (padicValNat 2 n % 32 = 16 ∨ 128 ∣ padicValNat 2 n) →
    (∀ d ∈ ({2, 9, 11, 12, 13, 20, 21, 24, 25, 29, 32, 35, 44, 48, 51, 56, 59, 64, 68, 69, 73, 76, 83, 85, 89, 95, 97, 111, 112, 113, 115, 116, 119, 123, 131, 133, 137, 149, 152, 155, 157, 173, 181, 185, 196, 200} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    5 ∣ 1 + 3 ^ n.factorization 3 → 5 ∣ n →
    padicValNat 2 n = ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p).factorization 2 →
    (1 + 2 ^ padicValNat 2 n ∣ n / 2 ^ padicValNat 2 n ∧
    padicValNat 2 n + 1 = ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) ∧
    (∀ q ∈ n.primeFactors.erase 2, ∀ r : ℕ, r.Prime → r ≠ 2 →
      r ∣ 1 + q ^ n.factorization q → r ∈ n.primeFactors.erase 2 ∧ r ≠ q))

def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    42 ≤ n.factorization 3 → n.factorization 3 % 4 = 2 →
    (∀ d ∈ ({58, 74, 86, 134, 146, 194, 218, 226, 254, 262, 326, 386, 394, 398, 478, 482} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    16 ∣ padicValNat 2 n →
    (padicValNat 2 n % 32 = 16 → ∀ q ∈ ({7, 11, 83, 331, 65537} : Finset ℕ), q ∣ n) →
    (padicValNat 2 n % 32 = 16 ∨ 128 ∣ padicValNat 2 n) →
    (∀ d ∈ ({2, 9, 11, 12, 13, 20, 21, 24, 25, 29, 32, 35, 44, 48, 51, 56, 59, 64, 68, 69, 73, 76, 83, 85, 89, 95, 97, 111, 112, 113, 115, 116, 119, 123, 131, 133, 137, 149, 152, 155, 157, 173, 181, 185, 196, 200} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    5 ∣ 1 + 3 ^ n.factorization 3 → 5 ∣ n →
    padicValNat 2 n = ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p).factorization 2 →
    ((∏ p ∈ n.primeFactors.erase 2, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p) =
      2 * (2 : ℚ) ^ padicValNat 2 n / ((2 : ℚ) ^ padicValNat 2 n + 1)) ∧
    (∀ q ∈ n.primeFactors.erase 2,
      q ^ n.factorization q ∣ (1 + 2 ^ padicValNat 2 n) *
        ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r)) ∧
    ((n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1 ∧ p % 4 = 3)).card +
      ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1 ∧ p % 8 = 7)).card ≤
      padicValNat 2 n + 1))

def H4 : Prop :=
  ∃ A4 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 17 ≤ n.primeFactors.card →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    42 ≤ n.factorization 3 → n.factorization 3 % 4 = 2 →
    (∀ d ∈ ({58, 74, 86, 134, 146, 194, 218, 226, 254, 262, 326, 386, 394, 398, 478, 482} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    16 ∣ padicValNat 2 n →
    (padicValNat 2 n % 32 = 16 → ∀ q ∈ ({7, 11, 83, 331, 65537} : Finset ℕ), q ∣ n) →
    (padicValNat 2 n % 32 = 16 ∨ 128 ∣ padicValNat 2 n) →
    (∀ d ∈ ({2, 9, 11, 12, 13, 20, 21, 24, 25, 29, 32, 35, 44, 48, 51, 56, 59, 64, 68, 69, 73, 76, 83, 85, 89, 95, 97, 111, 112, 113, 115, 116, 119, 123, 131, 133, 137, 149, 152, 155, 157, 173, 181, 185, 196, 200} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    5 ∣ 1 + 3 ^ n.factorization 3 → 5 ∣ n →
    padicValNat 2 n = ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p).factorization 2 →
    (1 + 2 ^ padicValNat 2 n ∣ n / 2 ^ padicValNat 2 n ∧
    padicValNat 2 n + 1 = ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) ∧
    (∀ q ∈ n.primeFactors.erase 2, ∀ r : ℕ, r.Prime → r ≠ 2 →
      r ∣ 1 + q ^ n.factorization q → r ∈ n.primeFactors.erase 2 ∧ r ≠ q)) →
    ((∏ p ∈ n.primeFactors.erase 2, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p) =
      2 * (2 : ℚ) ^ padicValNat 2 n / ((2 : ℚ) ^ padicValNat 2 n + 1)) ∧
    (∀ q ∈ n.primeFactors.erase 2,
      q ^ n.factorization q ∣ (1 + 2 ^ padicValNat 2 n) *
        ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r)) ∧
    ((n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1 ∧ p % 4 = 3)).card +
      ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1 ∧ p % 8 = 7)).card ≤
      padicValNat 2 n + 1)) →
    padicValNat 2 n ≤ A4

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R1.H4 := by
  intro h1 h2 h3 h4
  obtain ⟨A1, hB1⟩ := h1
  obtain ⟨A4, hB4⟩ := h4
  refine ⟨max A1 A4, fun n hn => ?_⟩
  by_cases hcut : n.primeFactors.card ≤ 16
  · intro a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    exact (hB1 n hn hcut a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11).trans (le_max_left A1 A4)
  · have hneg : 17 ≤ n.primeFactors.card := by omega
    intro a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    exact (hB4 n hn hneg a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 (h2 n hn a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) (h3 n hn a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)).trans (le_max_right A1 A4)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R1_H4_R1
