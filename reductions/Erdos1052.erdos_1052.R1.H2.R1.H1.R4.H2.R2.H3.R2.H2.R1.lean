import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H3_R2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H3_R2_H2_R1

def H1 : Prop :=
  ∃ M1 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ 16 →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    (2101 / 2097 : ℚ) < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    10 ≤ padicValNat 2 n →
    n / 2 ^ padicValNat 2 n ≤ M1

def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    (2101 / 2097 : ℚ) < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    10 ≤ padicValNat 2 n →
    (1 + 2 ^ padicValNat 2 n ∣ n / 2 ^ padicValNat 2 n ∧
    padicValNat 2 n + 1 = ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) ∧
    (∀ q ∈ n.primeFactors.erase 2, ∀ r : ℕ, r.Prime → r ≠ 2 →
      r ∣ 1 + q ^ n.factorization q → r ∈ n.primeFactors.erase 2 ∧ r ≠ q))

def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    (2101 / 2097 : ℚ) < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    10 ≤ padicValNat 2 n →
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
  ∃ M4 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 17 ≤ n.primeFactors.card →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    (2101 / 2097 : ℚ) < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    10 ≤ padicValNat 2 n →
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
    n / 2 ^ padicValNat 2 n ≤ M4

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H3_R2.H2 := by
  intro h1 h2 h3 h4
  obtain ⟨M1, hB1⟩ := h1
  obtain ⟨M4, hB4⟩ := h4
  refine ⟨max M1 M4, fun n hn => ?_⟩
  by_cases hcut : n.primeFactors.card ≤ 16
  · intro a1 a2 a3 a4 a5 a6
    exact (hB1 n hn hcut a1 a2 a3 a4 a5 a6).trans (le_max_left M1 M4)
  · have hneg : 17 ≤ n.primeFactors.card := by omega
    intro a1 a2 a3 a4 a5 a6
    exact (hB4 n hn hneg a1 a2 a3 a4 a5 a6 (h2 n hn a1 a2 a3 a4 a5 a6) (h3 n hn a1 a2 a3 a4 a5 a6)).trans (le_max_right M1 M4)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H3_R2_H2_R1
