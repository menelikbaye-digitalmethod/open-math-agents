import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H1_R2
import Mathlib

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H1_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n →
    n.factorization 2 = padicValNat 2 n ∧
    (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 = n.factorization 2 + 1) ∧
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      n.factorization 2 + 1

def H2 : Prop :=
  ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    q ∈ n.primeFactors → q ≠ 2 → q ∉ S → ¬ ((q + 1) / 2).Prime →
    n.factorization q = 1 ∧
    (q = 3 ∨ 4 ∣ q + 1 ∨ (q % 4 = 1 ∧ ∃ r : ℕ, r.Prime ∧ r ∣ (q + 1) / 2 ∧ r < (q + 1) / 2)) ∧
    q ∣ (1 + 2 ^ n.factorization 2) *
      ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r)

def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    (∀ q : ℕ, q.Prime → q ∣ 1 + 2 ^ n.factorization 2 →
      2 ^ ((n.factorization 2).factorization 2 + 1) ∣ q - 1 ∧ q ∈ n.primeFactors.erase 2) ∧
    (((n.primeFactors.erase 2).filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card +
      (1 + 2 ^ n.factorization 2).factorization 3 ≤ n.factorization 3)

def H4 : Prop :=
  ∀ K z : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) ∧
      ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → z ∈ S →
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      n.factorization 2 + 1 →
    (∀ r : ℕ, r.Prime → r ∣ 1 + 2 ^ n.factorization 2 →
      2 ^ ((n.factorization 2).factorization 2 + 1) ∣ r - 1 ∧ r ∈ n.primeFactors.erase 2) →
    (((n.primeFactors.erase 2).filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card +
      (1 + 2 ^ n.factorization 2).factorization 3 ≤ n.factorization 3) →
    ∀ q ∈ n.primeFactors, q ≠ 2 → q ∉ S → ¬ ((q + 1) / 2).Prime →
    n.factorization q = 1 →
    (q = 3 ∨ 4 ∣ q + 1 ∨ (q % 4 = 1 ∧ ∃ r : ℕ, r.Prime ∧ r ∣ (q + 1) / 2 ∧ r < (q + 1) / 2)) →
    q ∣ (1 + 2 ^ n.factorization 2) *
      ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r) →
    q ≤ B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H1_R2.H2 := by
  intro h1 h2 h3 h4 K z
  obtain ⟨B, hB⟩ := h4 K z
  refine ⟨B, ?_⟩
  intro n hn ha h2d hnsq S hS hbad hK hzS q hq hq2 hqS hnsg
  obtain ⟨hpad, _, hcard4⟩ := h1 n hn ha
  have ha1 : 1 ≤ n.factorization 2 := by omega
  obtain ⟨hq1, htri, hqshift⟩ := h2 n q hn ha S hS hq hq2 hqS hnsg
  obtain ⟨hferm, hmod3⟩ := h3 n hn ha1
  exact hB n hn ha h2d hnsq S hS hbad hK hzS hcard4 hferm hmod3 q hq hq2 hqS hnsg hq1 htri hqshift

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H1_R2_H2_R1
